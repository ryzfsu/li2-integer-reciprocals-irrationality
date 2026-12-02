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
def q11EdgeS000G001082P04U : Rat := ((2070498510598804770451 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082P04LogArgument : Rat := ((4286974927993968269488567209134874802743401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082P04AtanArgument : Rat := ((2070498510598804770451 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082P04U_exact : q11EdgeS000G001082X - pinnedEdge 4 = q11EdgeS000G001082P04U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 32 - (24 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (2070498510598804770451 : Int) * 1250001654522545245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G001082X - pinnedEdge 4) = N3.frac (2070498510598804770451) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082P04U = N3.frac (2070498510598804770451) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2070498510598804770451 : Int) * 1250001654522545245000 = (2070498510598804770451 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X - pinnedEdge 4) = q11EdgeS000G001082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082P04LogArgument_exact : q11EdgeS000G001082P04U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082P04LogArgument := by
  have hBridge1 : q11EdgeS000G001082P04U = N3.frac (2070498510598804770451) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070498510598804770451 : Int) * (2070498510598804770451 : Int) * (1562504136309100557352723993072110025000000 : Int) = (4286964082391868870357942209134874802743401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082P04U * q11EdgeS000G001082P04U) = N3.frac (4286964082391868870357942209134874802743401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04U ^ 2) = (q11EdgeS000G001082P04U * q11EdgeS000G001082P04U) := pow_two q11EdgeS000G001082P04U
  have hBridge8 : (q11EdgeS000G001082P04U ^ 2) = N3.frac (4286964082391868870357942209134874802743401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt10 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658653235000000 : Int) * (658653235000000 : Int) * (62500165452364022294108959722884401 : Int) = (433824083975965225000000000000 : Int) * 250000330904509049 * 250000330904509049 := rfl
  have hBridge14 : (q11EdgeS000G001082Y * q11EdgeS000G001082Y) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G001082Y ^ 2) = (q11EdgeS000G001082Y * q11EdgeS000G001082Y) := pow_two q11EdgeS000G001082Y
  have hBridge16 : (q11EdgeS000G001082Y ^ 2) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := hBridge15.trans hBridge14
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4286964082391868870357942209134874802743401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (4286974927993968269488567209134874802743401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082P04U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (4286974927993968269488567209134874802743401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082P04LogArgument = N3.frac (4286974927993968269488567209134874802743401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4286974927993968269488567209134874802743401 : Int) * 1562504136309100557352723993072110025000000 = (4286974927993968269488567209134874802743401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082P04U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082P04AtanArgument_exact : q11EdgeS000G001082P04U / q11EdgeS000G001082Y = q11EdgeS000G001082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G001082P04U = N3.frac (2070498510598804770451) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2070498510598804770451 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (2070498510598804770451 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082P04U / q11EdgeS000G001082Y) = N3.frac (2070498510598804770451) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082P04AtanArgument = N3.frac (2070498510598804770451) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2070498510598804770451 : Int) * 3293266175000000000 = (2070498510598804770451 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082P04U / q11EdgeS000G001082Y) = q11EdgeS000G001082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082P04LogK : Int := 2
def q11EdgeS000G001082P04LogDown : Rat := ((754170608541 : Rat) / 1099511627776)
def q11EdgeS000G001082P04LogUp : Rat := ((377085304271 : Rat) / 549755813888)
def q11EdgeS000G001082P04LogY : Rat := ((-345341019235 : Rat) / 1853682236317)
theorem q11EdgeS000G001082P04LogK_exact : logRed q11EdgeS000G001082P04LogArgument = q11EdgeS000G001082P04LogK := by
  have hBridge1 : q11EdgeS000G001082P04LogArgument = N3.frac (4286974927993968269488567209134874802743401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (309931653177891047192415428939380336816601 : Int) * 4286974927993968269488567209134874802743401 + (-850346053933580486731625918336484543265512 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082P04LogArgument.num = (4286974927993968269488567209134874802743401 : Int) ∧ q11EdgeS000G001082P04LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (309931653177891047192415428939380336816601) (-850346053933580486731625918336484543265512) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4286974927993968269488567209134874802743401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4286974927993968269488567209134874802743401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4286974927993968269488567209134874802743401 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562504136309100557352723993072110025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562504136309100557352723993072110025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562504136309100557352723993072110025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125008272618201114705447986144220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4286974927993968269488567209134874802743401 : Int) * 1 * (3125008272618201114705447986144220050000000 : Int) = (4286974927993968269488567209134874802743401 : Int) * 1562504136309100557352723993072110025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082P04LogArgument / pow2z (1 : Int)) = N3.frac (4286974927993968269488567209134874802743401) (3125008272618201114705447986144220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (3125008272618201114705447986144220050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125008272618201114705447986144220049999999 rfl
  have hInt41 : (4 : Int) * 3125008272618201114705447986144220050000000 < (4286974927993968269488567209134874802743401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360891693509100349643909682827744208230202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G001082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G001082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4286974927993968269488567209134874802743401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G001082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G001082P04LogDown_exact : rdn (q11EdgeS000G001082P04LogArgument / pow2z q11EdgeS000G001082P04LogK) = q11EdgeS000G001082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P04LogArgument = N3.frac (4286974927993968269488567209134874802743401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250016545236402229410895972288440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4286974927993968269488567209134874802743401 : Int) * 1 * (6250016545236402229410895972288440100000000 : Int) = (4286974927993968269488567209134874802743401 : Int) * 1562504136309100557352723993072110025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P04LogArgument / pow2z q11EdgeS000G001082P04LogK) = N3.frac (4286974927993968269488567209134874802743401) (6250016545236402229410895972288440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250016545236402229410895972288440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754170608541 : Int) * 6250016545236402229410895972288440100000000 ≤ (4286974927993968269488567209134874802743401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1292518234803863781044868497736849852306176 rfl
  have hInt18 : (4286974927993968269488567209134874802743401 : Int) * 1099511627776 < ((754170608541 : Int)+1) * 6250016545236402229410895972288440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4957498310432538448366027474551590247693823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082P04LogArgument / pow2z q11EdgeS000G001082P04LogK)) = N3.frac (754170608541) 1099511627776 := root129_rdn_cert (754170608541 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P04LogDown = N3.frac (754170608541) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754170608541 : Int) * 1099511627776 = (754170608541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082P04LogArgument / pow2z q11EdgeS000G001082P04LogK)) = q11EdgeS000G001082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P04LogUp_exact : rup (q11EdgeS000G001082P04LogArgument / pow2z q11EdgeS000G001082P04LogK) = q11EdgeS000G001082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P04LogArgument = N3.frac (4286974927993968269488567209134874802743401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250016545236402229410895972288440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4286974927993968269488567209134874802743401 : Int) * 1 * (6250016545236402229410895972288440100000000 : Int) = (4286974927993968269488567209134874802743401 : Int) * 1562504136309100557352723993072110025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P04LogArgument / pow2z q11EdgeS000G001082P04LogK) = N3.frac (4286974927993968269488567209134874802743401) (6250016545236402229410895972288440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250016545236402229410895972288440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754170608542 : Int)-1) * 6250016545236402229410895972288440100000000 < (4286974927993968269488567209134874802743401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1292518234803863781044868497736849852306175 rfl
  have hInt18 : (4286974927993968269488567209134874802743401 : Int) * 1099511627776 ≤ (754170608542 : Int) * 6250016545236402229410895972288440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957498310432538448366027474551590247693824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082P04LogArgument / pow2z q11EdgeS000G001082P04LogK)) = N3.frac (754170608542) 1099511627776 := root129_rup_cert (754170608542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P04LogUp = N3.frac (377085304271) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754170608542 : Int) * 549755813888 = (377085304271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082P04LogArgument / pow2z q11EdgeS000G001082P04LogK)) = q11EdgeS000G001082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P04LogY_exact : logCoordinate q11EdgeS000G001082P04LogDown = q11EdgeS000G001082P04LogY := by
  have hBridge1 : q11EdgeS000G001082P04LogDown = N3.frac (754170608541) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754170608541 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345341019235 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082P04LogDown - (1 : Rat)) = N3.frac (-345341019235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754170608541 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853682236317 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082P04LogDown + (1 : Rat)) = N3.frac (1853682236317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345341019235 : Int) * 1099511627776 * (1853682236317 : Int) = (-345341019235 : Int) * 1099511627776 * (1853682236317 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082P04LogDown - (1 : Rat)) / (q11EdgeS000G001082P04LogDown + (1 : Rat))) = N3.frac (-345341019235) (1853682236317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082P04LogDown = ((q11EdgeS000G001082P04LogDown - (1 : Rat)) / (q11EdgeS000G001082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082P04LogDown = N3.frac (-345341019235) (1853682236317) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt23 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345341019235 : Int) * 1853682236317 = (-345341019235 : Int) * 1853682236317 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082P04LogDown = q11EdgeS000G001082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082P04LogH0 : Rat := ((335882815727798889398781994259591094227299094386963188318456650786371920859692242912099209010670382692321500062356766252679132 : Rat) / 331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157)
def q11EdgeS000G001082P04LogH1 : Rat := ((32890546997141481253784110278365627306058378405156029072868776140667700577771078284936224057316092711 : Rat) / 96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213)
def q11EdgeS000G001082P04LogH2 : Rat := ((28831811185434640365609512610381673840269626202460762084902097381385744336992 : Rat) / 140577225566517894179940910543492583517588494196883585028886993270221541615585)
def q11EdgeS000G001082P04LogH3 : Rat := ((1201347563150242287758641822502749248904334237717279 : Rat) / 8182280943839772034370432301395297309804049509606853)
def q11EdgeS000G001082P04LogH4 : Rat := ((38870859941705554330836404 : Rat) / 340177645490482229138724411)
def q11EdgeS000G001082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P04LogP1 : Rat := ((119260419566268639985225 : Rat) / 3436137833237194233724489)
def q11EdgeS000G001082P04LogP2 : Rat := ((14223047675122431863056347249266361688218300625 : Rat) / 11807043209004000049596583407496821514868758311121)
def q11EdgeS000G001082P04LogP3 : Rat := ((1696246633246142963723646388742653806975607996333032499086474608265625 : Rat) / 40570627869124933385264332047184006787182826608047210686547472805258742169)
def q11EdgeS000G001082P04LogP4 : Rat := ((202295085168805614075393985836432590297053138295655262640236771202297964439980565162875390625 : Rat) / 139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641)
def q11EdgeS000G001082P04LogP5 : Rat := ((24125796733425806018418599964402123059893890956860977610803346958604568203166117456863526167338284963406016103515625 : Rat) / 479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449)
def q11EdgeS000G001082P04LogP6 : Rat := ((2877252640798875035966339017365331549236411354820261922854058306737996104721193977389497087710816222435105594663972156968443299570556640625 : Rat) / 1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561)
theorem q11EdgeS000G001082P04LogH6_exact : hsum (q11EdgeS000G001082P04LogY ^ 2) 6 0 = q11EdgeS000G001082P04LogH6 := by
  have hBridge1 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt2 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge6 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge8 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082P04LogH5_exact : hsum (q11EdgeS000G001082P04LogY ^ 2) 5 1 = q11EdgeS000G001082P04LogH5 := by
  have hBridge1 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt2 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge6 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge8 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119260419566268639985225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3436137833237194233724489 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH6)) = q11EdgeS000G001082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 5 0 q11EdgeS000G001082P04LogH6 q11EdgeS000G001082P04LogH5 q11EdgeS000G001082P04LogH6_exact hBridge32
theorem q11EdgeS000G001082P04LogH4_exact : hsum (q11EdgeS000G001082P04LogY ^ 2) 4 2 = q11EdgeS000G001082P04LogH4 := by
  have hBridge1 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt2 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge6 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge8 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P04LogH4 = N3.frac (38870859941705554330836404) (340177645490482229138724411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37797516165609136570969379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119260419566268639985225 : Int) * (1 : Int) * (37797516165609136570969379 : Int) = (119260419566268639985225 : Int) * 3436137833237194233724489 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH5) = N3.frac (119260419566268639985225) (37797516165609136570969379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37797516165609136570969379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340177645490482229138724411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37797516165609136570969379 + (119260419566268639985225 : Int) * 9) * (340177645490482229138724411 : Int) = (38870859941705554330836404 : Int) * 9 * 37797516165609136570969379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH5)) = N3.frac (38870859941705554330836404) (340177645490482229138724411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340177645490482229138724411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340177645490482229138724411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38870859941705554330836404 : Int) * 340177645490482229138724411 = (38870859941705554330836404 : Int) * 340177645490482229138724411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH5)) = q11EdgeS000G001082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 4 1 q11EdgeS000G001082P04LogH5 q11EdgeS000G001082P04LogH4 q11EdgeS000G001082P04LogH5_exact hBridge32
theorem q11EdgeS000G001082P04LogH3_exact : hsum (q11EdgeS000G001082P04LogY ^ 2) 3 3 = q11EdgeS000G001082P04LogH3 := by
  have hBridge1 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt2 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge6 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge8 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P04LogH3 = N3.frac (1201347563150242287758641822502749248904334237717279) (8182280943839772034370432301395297309804049509606853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P04LogH4 = N3.frac (38870859941705554330836404) (340177645490482229138724411) := rfl
  have hInt19 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340177645490482229138724411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168897277691396004910061757342185329972007072800979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119260419566268639985225 : Int) * (38870859941705554330836404 : Int) * (1168897277691396004910061757342185329972007072800979 : Int) = (4635755065549468978368580737223416990332452130900 : Int) * 3436137833237194233724489 * 340177645490482229138724411 := rfl
  have hBridge23 : ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH4) = N3.frac (4635755065549468978368580737223416990332452130900) (1168897277691396004910061757342185329972007072800979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168897277691396004910061757342185329972007072800979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8182280943839772034370432301395297309804049509606853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168897277691396004910061757342185329972007072800979 + (4635755065549468978368580737223416990332452130900 : Int) * 7) * (8182280943839772034370432301395297309804049509606853 : Int) = (1201347563150242287758641822502749248904334237717279 : Int) * 7 * 1168897277691396004910061757342185329972007072800979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH4)) = N3.frac (1201347563150242287758641822502749248904334237717279) (8182280943839772034370432301395297309804049509606853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8182280943839772034370432301395297309804049509606853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8182280943839772034370432301395297309804049509606853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1201347563150242287758641822502749248904334237717279 : Int) * 8182280943839772034370432301395297309804049509606853 = (1201347563150242287758641822502749248904334237717279 : Int) * 8182280943839772034370432301395297309804049509606853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH4)) = q11EdgeS000G001082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 3 2 q11EdgeS000G001082P04LogH4 q11EdgeS000G001082P04LogH3 q11EdgeS000G001082P04LogH4_exact hBridge32
theorem q11EdgeS000G001082P04LogH2_exact : hsum (q11EdgeS000G001082P04LogY ^ 2) 2 4 = q11EdgeS000G001082P04LogH2 := by
  have hBridge1 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt2 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge6 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge8 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P04LogH2 = N3.frac (28831811185434640365609512610381673840269626202460762084902097381385744336992) (140577225566517894179940910543492583517588494196883585028886993270221541615585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P04LogH3 = N3.frac (1201347563150242287758641822502749248904334237717279) (8182280943839772034370432301395297309804049509606853) := rfl
  have hInt19 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8182280943839772034370432301395297309804049509606853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28115445113303578835988182108698516703517698839376717005777398654044308323117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119260419566268639985225 : Int) * (1201347563150242287758641822502749248904334237717279 : Int) * (28115445113303578835988182108698516703517698839376717005777398654044308323117 : Int) = (143273214426212305924266100336631427350385472616809015824939745468287202775 : Int) * 3436137833237194233724489 * 8182280943839772034370432301395297309804049509606853 := rfl
  have hBridge23 : ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH3) = N3.frac (143273214426212305924266100336631427350385472616809015824939745468287202775) (28115445113303578835988182108698516703517698839376717005777398654044308323117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28115445113303578835988182108698516703517698839376717005777398654044308323117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140577225566517894179940910543492583517588494196883585028886993270221541615585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28115445113303578835988182108698516703517698839376717005777398654044308323117 + (143273214426212305924266100336631427350385472616809015824939745468287202775 : Int) * 5) * (140577225566517894179940910543492583517588494196883585028886993270221541615585 : Int) = (28831811185434640365609512610381673840269626202460762084902097381385744336992 : Int) * 5 * 28115445113303578835988182108698516703517698839376717005777398654044308323117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH3)) = N3.frac (28831811185434640365609512610381673840269626202460762084902097381385744336992) (140577225566517894179940910543492583517588494196883585028886993270221541615585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140577225566517894179940910543492583517588494196883585028886993270221541615585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140577225566517894179940910543492583517588494196883585028886993270221541615585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28831811185434640365609512610381673840269626202460762084902097381385744336992 : Int) * 140577225566517894179940910543492583517588494196883585028886993270221541615585 = (28831811185434640365609512610381673840269626202460762084902097381385744336992 : Int) * 140577225566517894179940910543492583517588494196883585028886993270221541615585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH3)) = q11EdgeS000G001082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 2 3 q11EdgeS000G001082P04LogH3 q11EdgeS000G001082P04LogH2 q11EdgeS000G001082P04LogH3_exact hBridge32
theorem q11EdgeS000G001082P04LogH1_exact : hsum (q11EdgeS000G001082P04LogY ^ 2) 1 5 = q11EdgeS000G001082P04LogH1 := by
  have hBridge1 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt2 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge6 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge8 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P04LogH1 = N3.frac (32890546997141481253784110278365627306058378405156029072868776140667700577771078284936224057316092711) (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P04LogH2 = N3.frac (28831811185434640365609512610381673840269626202460762084902097381385744336992) (140577225566517894179940910543492583517588494196883585028886993270221541615585) := rfl
  have hInt19 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140577225566517894179940910543492583517588494196883585028886993270221541615585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119260419566268639985225 : Int) * (28831811185434640365609512610381673840269626202460762084902097381385744336992 : Int) * (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 : Int) = (687698779766074483080755052551581367530738894302703709858114875944516825551396278386837431660188640 : Int) * 3436137833237194233724489 * 140577225566517894179940910543492583517588494196883585028886993270221541615585 := rfl
  have hBridge23 : ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH2) = N3.frac (687698779766074483080755052551581367530738894302703709858114875944516825551396278386837431660188640) (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 + (687698779766074483080755052551581367530738894302703709858114875944516825551396278386837431660188640 : Int) * 3) * (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 : Int) = (32890546997141481253784110278365627306058378405156029072868776140667700577771078284936224057316092711 : Int) * 3 * 96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH2)) = N3.frac (32890546997141481253784110278365627306058378405156029072868776140667700577771078284936224057316092711) (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32890546997141481253784110278365627306058378405156029072868776140667700577771078284936224057316092711 : Int) * 96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 = (32890546997141481253784110278365627306058378405156029072868776140667700577771078284936224057316092711 : Int) * 96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH2)) = q11EdgeS000G001082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 1 4 q11EdgeS000G001082P04LogH2 q11EdgeS000G001082P04LogH1 q11EdgeS000G001082P04LogH2_exact hBridge32
theorem q11EdgeS000G001082P04LogH0_exact : hsum (q11EdgeS000G001082P04LogY ^ 2) 0 6 = q11EdgeS000G001082P04LogH0 := by
  have hBridge1 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt2 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge6 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge8 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P04LogH0 = N3.frac (335882815727798889398781994259591094227299094386963188318456650786371920859692242912099209010670382692321500062356766252679132) (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P04LogH1 = N3.frac (32890546997141481253784110278365627306058378405156029072868776140667700577771078284936224057316092711) (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213) := rfl
  have hInt19 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119260419566268639985225 : Int) * (32890546997141481253784110278365627306058378405156029072868776140667700577771078284936224057316092711 : Int) * (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 : Int) = (3922540434643170173048370972623148943133828415045149344252572804510915344760232212966572925061197634168439068125037770194975 : Int) * 3436137833237194233724489 * 96608544652126220312110065677442137815582918532559976089031983794169551256659046019648159876967712213 := rfl
  have hBridge23 : ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH1) = N3.frac (3922540434643170173048370972623148943133828415045149344252572804510915344760232212966572925061197634168439068125037770194975) (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 + (3922540434643170173048370972623148943133828415045149344252572804510915344760232212966572925061197634168439068125037770194975 : Int) * 1) * (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 : Int) = (335882815727798889398781994259591094227299094386963188318456650786371920859692242912099209010670382692321500062356766252679132 : Int) * 1 * 331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH1)) = N3.frac (335882815727798889398781994259591094227299094386963188318456650786371920859692242912099209010670382692321500062356766252679132) (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335882815727798889398781994259591094227299094386963188318456650786371920859692242912099209010670382692321500062356766252679132 : Int) * 331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 = (335882815727798889398781994259591094227299094386963188318456650786371920859692242912099209010670382692321500062356766252679132 : Int) * 331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P04LogY ^ 2) * q11EdgeS000G001082P04LogH1)) = q11EdgeS000G001082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 0 5 q11EdgeS000G001082P04LogH1 q11EdgeS000G001082P04LogH0 q11EdgeS000G001082P04LogH1_exact hBridge32
theorem q11EdgeS000G001082P04LogP0_exact : (q11EdgeS000G001082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P04LogP0 := by
  have hBridge1 : q11EdgeS000G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082P04LogP1_exact : (q11EdgeS000G001082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P04LogP1 := by
  have hBridge1 : q11EdgeS000G001082P04LogP1 = N3.frac (119260419566268639985225) (3436137833237194233724489) := rfl
  have hBridge2 : q11EdgeS000G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt4 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge8 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge10 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119260419566268639985225 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1 * 3436137833237194233724489 := rfl
  have hBridge15 : (q11EdgeS000G001082P04LogP0 * (q11EdgeS000G001082P04LogY ^ 2)) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119260419566268639985225 : Int) * 3436137833237194233724489 = (119260419566268639985225 : Int) * 3436137833237194233724489 := rfl
  have hBridge19 : (q11EdgeS000G001082P04LogP0 * (q11EdgeS000G001082P04LogY ^ 2)) = q11EdgeS000G001082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 0 q11EdgeS000G001082P04LogP0 q11EdgeS000G001082P04LogP1 q11EdgeS000G001082P04LogP0_exact hBridge19
theorem q11EdgeS000G001082P04LogP2_exact : (q11EdgeS000G001082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P04LogP2 := by
  have hBridge1 : q11EdgeS000G001082P04LogP2 = N3.frac (14223047675122431863056347249266361688218300625) (11807043209004000049596583407496821514868758311121) := rfl
  have hBridge2 : q11EdgeS000G001082P04LogP1 = N3.frac (119260419566268639985225) (3436137833237194233724489) := rfl
  have hBridge3 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt4 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge8 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge10 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge9.trans hBridge8
  have hInt11 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11807043209004000049596583407496821514868758311121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119260419566268639985225 : Int) * (119260419566268639985225 : Int) * (11807043209004000049596583407496821514868758311121 : Int) = (14223047675122431863056347249266361688218300625 : Int) * 3436137833237194233724489 * 3436137833237194233724489 := rfl
  have hBridge15 : (q11EdgeS000G001082P04LogP1 * (q11EdgeS000G001082P04LogY ^ 2)) = N3.frac (14223047675122431863056347249266361688218300625) (11807043209004000049596583407496821514868758311121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11807043209004000049596583407496821514868758311121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11807043209004000049596583407496821514868758311121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14223047675122431863056347249266361688218300625 : Int) * 11807043209004000049596583407496821514868758311121 = (14223047675122431863056347249266361688218300625 : Int) * 11807043209004000049596583407496821514868758311121 := rfl
  have hBridge19 : (q11EdgeS000G001082P04LogP1 * (q11EdgeS000G001082P04LogY ^ 2)) = q11EdgeS000G001082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 1 q11EdgeS000G001082P04LogP1 q11EdgeS000G001082P04LogP2 q11EdgeS000G001082P04LogP1_exact hBridge19
theorem q11EdgeS000G001082P04LogP3_exact : (q11EdgeS000G001082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P04LogP3 := by
  have hBridge1 : q11EdgeS000G001082P04LogP3 = N3.frac (1696246633246142963723646388742653806975607996333032499086474608265625) (40570627869124933385264332047184006787182826608047210686547472805258742169) := rfl
  have hBridge2 : q11EdgeS000G001082P04LogP2 = N3.frac (14223047675122431863056347249266361688218300625) (11807043209004000049596583407496821514868758311121) := rfl
  have hBridge3 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt4 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge8 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge10 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge9.trans hBridge8
  have hInt11 : (11807043209004000049596583407496821514868758311121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40570627869124933385264332047184006787182826608047210686547472805258742169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14223047675122431863056347249266361688218300625 : Int) * (119260419566268639985225 : Int) * (40570627869124933385264332047184006787182826608047210686547472805258742169 : Int) = (1696246633246142963723646388742653806975607996333032499086474608265625 : Int) * 11807043209004000049596583407496821514868758311121 * 3436137833237194233724489 := rfl
  have hBridge15 : (q11EdgeS000G001082P04LogP2 * (q11EdgeS000G001082P04LogY ^ 2)) = N3.frac (1696246633246142963723646388742653806975607996333032499086474608265625) (40570627869124933385264332047184006787182826608047210686547472805258742169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40570627869124933385264332047184006787182826608047210686547472805258742169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40570627869124933385264332047184006787182826608047210686547472805258742169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1696246633246142963723646388742653806975607996333032499086474608265625 : Int) * 40570627869124933385264332047184006787182826608047210686547472805258742169 = (1696246633246142963723646388742653806975607996333032499086474608265625 : Int) * 40570627869124933385264332047184006787182826608047210686547472805258742169 := rfl
  have hBridge19 : (q11EdgeS000G001082P04LogP2 * (q11EdgeS000G001082P04LogY ^ 2)) = q11EdgeS000G001082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 2 q11EdgeS000G001082P04LogP2 q11EdgeS000G001082P04LogP3 q11EdgeS000G001082P04LogP2_exact hBridge19
theorem q11EdgeS000G001082P04LogP4_exact : (q11EdgeS000G001082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P04LogP4 := by
  have hBridge1 : q11EdgeS000G001082P04LogP4 = N3.frac (202295085168805614075393985836432590297053138295655262640236771202297964439980565162875390625) (139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641) := rfl
  have hBridge2 : q11EdgeS000G001082P04LogP3 = N3.frac (1696246633246142963723646388742653806975607996333032499086474608265625) (40570627869124933385264332047184006787182826608047210686547472805258742169) := rfl
  have hBridge3 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt4 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge8 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge10 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge9.trans hBridge8
  have hInt11 : (40570627869124933385264332047184006787182826608047210686547472805258742169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1696246633246142963723646388742653806975607996333032499086474608265625 : Int) * (119260419566268639985225 : Int) * (139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641 : Int) = (202295085168805614075393985836432590297053138295655262640236771202297964439980565162875390625 : Int) * 40570627869124933385264332047184006787182826608047210686547472805258742169 * 3436137833237194233724489 := rfl
  have hBridge15 : (q11EdgeS000G001082P04LogP3 * (q11EdgeS000G001082P04LogY ^ 2)) = N3.frac (202295085168805614075393985836432590297053138295655262640236771202297964439980565162875390625) (139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202295085168805614075393985836432590297053138295655262640236771202297964439980565162875390625 : Int) * 139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641 = (202295085168805614075393985836432590297053138295655262640236771202297964439980565162875390625 : Int) * 139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641 := rfl
  have hBridge19 : (q11EdgeS000G001082P04LogP3 * (q11EdgeS000G001082P04LogY ^ 2)) = q11EdgeS000G001082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 3 q11EdgeS000G001082P04LogP3 q11EdgeS000G001082P04LogP4 q11EdgeS000G001082P04LogP3_exact hBridge19
theorem q11EdgeS000G001082P04LogP5_exact : (q11EdgeS000G001082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P04LogP5 := by
  have hBridge1 : q11EdgeS000G001082P04LogP5 = N3.frac (24125796733425806018418599964402123059893890956860977610803346958604568203166117456863526167338284963406016103515625) (479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449) := rfl
  have hBridge2 : q11EdgeS000G001082P04LogP4 = N3.frac (202295085168805614075393985836432590297053138295655262640236771202297964439980565162875390625) (139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641) := rfl
  have hBridge3 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt4 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge8 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge10 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge9.trans hBridge8
  have hInt11 : (139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202295085168805614075393985836432590297053138295655262640236771202297964439980565162875390625 : Int) * (119260419566268639985225 : Int) * (479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449 : Int) = (24125796733425806018418599964402123059893890956860977610803346958604568203166117456863526167338284963406016103515625 : Int) * 139406269339287475197850022622571627439513590956075001571474724089710752174111177517529812232276641 * 3436137833237194233724489 := rfl
  have hBridge15 : (q11EdgeS000G001082P04LogP4 * (q11EdgeS000G001082P04LogY ^ 2)) = N3.frac (24125796733425806018418599964402123059893890956860977610803346958604568203166117456863526167338284963406016103515625) (479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24125796733425806018418599964402123059893890956860977610803346958604568203166117456863526167338284963406016103515625 : Int) * 479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449 = (24125796733425806018418599964402123059893890956860977610803346958604568203166117456863526167338284963406016103515625 : Int) * 479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449 := rfl
  have hBridge19 : (q11EdgeS000G001082P04LogP4 * (q11EdgeS000G001082P04LogY ^ 2)) = q11EdgeS000G001082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 4 q11EdgeS000G001082P04LogP4 q11EdgeS000G001082P04LogP5 q11EdgeS000G001082P04LogP4_exact hBridge19
theorem q11EdgeS000G001082P04LogP6_exact : (q11EdgeS000G001082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P04LogP6 := by
  have hBridge1 : q11EdgeS000G001082P04LogP6 = N3.frac (2877252640798875035966339017365331549236411354820261922854058306737996104721193977389497087710816222435105594663972156968443299570556640625) (1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561) := rfl
  have hBridge2 : q11EdgeS000G001082P04LogP5 = N3.frac (24125796733425806018418599964402123059893890956860977610803346958604568203166117456863526167338284963406016103515625) (479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449) := rfl
  have hBridge3 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hInt4 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge8 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge10 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge9.trans hBridge8
  have hInt11 : (479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24125796733425806018418599964402123059893890956860977610803346958604568203166117456863526167338284963406016103515625 : Int) * (119260419566268639985225 : Int) * (1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561 : Int) = (2877252640798875035966339017365331549236411354820261922854058306737996104721193977389497087710816222435105594663972156968443299570556640625 : Int) * 479019156267179970022703641106735851780902259699737429977206461734287165245212136650985044856578910617825484840161224361449 * 3436137833237194233724489 := rfl
  have hBridge15 : (q11EdgeS000G001082P04LogP5 * (q11EdgeS000G001082P04LogY ^ 2)) = N3.frac (2877252640798875035966339017365331549236411354820261922854058306737996104721193977389497087710816222435105594663972156968443299570556640625) (1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2877252640798875035966339017365331549236411354820261922854058306737996104721193977389497087710816222435105594663972156968443299570556640625 : Int) * 1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561 = (2877252640798875035966339017365331549236411354820261922854058306737996104721193977389497087710816222435105594663972156968443299570556640625 : Int) * 1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561 := rfl
  have hBridge19 : (q11EdgeS000G001082P04LogP5 * (q11EdgeS000G001082P04LogY ^ 2)) = q11EdgeS000G001082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04LogY ^ 2) 5 q11EdgeS000G001082P04LogP5 q11EdgeS000G001082P04LogP6 q11EdgeS000G001082P04LogP5_exact hBridge19
def q11EdgeS000G001082P04LogPositive : QI := ⟨((1109727837627 : Rat) / 1099511627776), ((554863919557 : Rat) / 549755813888)⟩
theorem q11EdgeS000G001082P04LogPositive_exact : logPos q11EdgeS000G001082P04LogArgument q11EdgeS000G001082P04LogK = q11EdgeS000G001082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082P04LogArgument q11EdgeS000G001082P04LogK q11EdgeS000G001082P04LogDown q11EdgeS000G001082P04LogUp q11EdgeS000G001082P04LogY q11EdgeS000G001082P04LogH0 q11EdgeS000G001082P04LogP6 q11EdgeS000G001082P04LogPositive
    q11EdgeS000G001082P04LogDown_exact q11EdgeS000G001082P04LogUp_exact q11EdgeS000G001082P04LogY_exact q11EdgeS000G001082P04LogH0_exact q11EdgeS000G001082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P04LogDown = N3.frac (754170608541) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082P04LogUp = N3.frac (377085304271) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G001082P04LogY = N3.frac (-345341019235) (1853682236317) := rfl
  have hBridge7 : q11EdgeS000G001082P04LogH0 = N3.frac (335882815727798889398781994259591094227299094386963188318456650786371920859692242912099209010670382692321500062356766252679132) (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157) := rfl
  have hBridge8 : q11EdgeS000G001082P04LogP6 = N3.frac (2877252640798875035966339017365331549236411354820261922854058306737996104721193977389497087710816222435105594663972156968443299570556640625) (1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754170608541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754170608540 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853682236317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853682236316 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345341019235 : Int) * 1 < (0 : Int) * 1853682236317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345341019234 rfl
  have hBridge16 : q11EdgeS000G001082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082P04LogY) = N3.frac (345341019235) (1853682236317) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345341019235) (1853682236317))
  have hInt18 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345341019235 : Int) * (335882815727798889398781994259591094227299094386963188318456650786371920859692242912099209010670382692321500062356766252679132 : Int) * (615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 : Int) = (-115994113926959756788076410265173107654784394016786334950321065544730143397470876595687545353182205949593810239838401713898862994295104020 : Int) * 1853682236317 * 331960275293155719225733623286967945284165265971918038974204077981861005514932010699132636085609185058153060994231728482484157 := rfl
  have hBridge22 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0) = N3.frac (-115994113926959756788076410265173107654784394016786334950321065544730143397470876595687545353182205949593810239838401713898862994295104020) (615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115994113926959756788076410265173107654784394016786334950321065544730143397470876595687545353182205949593810239838401713898862994295104020 : Int) * (615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 : Int) = (-231988227853919513576152820530346215309568788033572669900642131089460286794941753191375090706364411899187620479676803427797725988590208040 : Int) * 1 * 615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) = N3.frac (-231988227853919513576152820530346215309568788033572669900642131089460286794941753191375090706364411899187620479676803427797725988590208040) (615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3051116186571703934631080270947173458471498872666249158150771383377330246415163569190483069917580552240524894888030669567948181580225330825900650419532165781837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345341019235 : Int) * (2877252640798875035966339017365331549236411354820261922854058306737996104721193977389497087710816222435105594663972156968443299570556640625 : Int) * (3051116186571703934631080270947173458471498872666249158150771383377330246415163569190483069917580552240524894888030669567948181580225330825900650419532165781837 : Int) = (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875 : Int) * 1853682236317 * 1645975845695016732924962855721060183482236701168009749369207578049688686865860571074709953085452935803197886521914611227089112495135375600018824561 := rfl
  have hBridge32 : ((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) = N3.frac (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875) (3051116186571703934631080270947173458471498872666249158150771383377330246415163569190483069917580552240524894888030669567948181580225330825900650419532165781837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853682236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345341019235 : Int) * (-345341019235 : Int) * (3436137833237194233724489 : Int) = (119260419566268639985225 : Int) * 1853682236317 * 1853682236317 := rfl
  have hBridge37 : (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) = N3.frac (119260419566268639985225) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082P04LogY ^ 2) = (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogY) := pow_two q11EdgeS000G001082P04LogY
  have hBridge39 : (q11EdgeS000G001082P04LogY ^ 2) = N3.frac (119260419566268639985225) (3436137833237194233724489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3436137833237194233724489 - (119260419566268639985225 : Int) * 1) * (3436137833237194233724489 : Int) = (3316877413670925593739264 : Int) * 1 * 3436137833237194233724489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2)) = N3.frac (3316877413670925593739264) (3436137833237194233724489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3051116186571703934631080270947173458471498872666249158150771383377330246415163569190483069917580552240524894888030669567948181580225330825900650419532165781837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3436137833237194233724489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2945218980401378347600479497765600063041677045883323085090418464659316546123905554092984462725775616025231889894958753244363354091884020232188136638598623526912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316877413670925593739264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875 : Int) * 3436137833237194233724489 * (2945218980401378347600479497765600063041677045883323085090418464659316546123905554092984462725775616025231889894958753244363354091884020232188136638598623526912 : Int) = (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875 : Int) * 3051116186571703934631080270947173458471498872666249158150771383377330246415163569190483069917580552240524894888030669567948181580225330825900650419532165781837 * (3316877413670925593739264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))) = N3.frac (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875) (2945218980401378347600479497765600063041677045883323085090418464659316546123905554092984462725775616025231889894958753244363354091884020232188136638598623526912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2945218980401378347600479497765600063041677045883323085090418464659316546123905554092984462725775616025231889894958753244363354091884020232188136638598623526912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1472609490200689173800239748882800031520838522941661542545209232329658273061952777046492231362887808012615944947479376622181677045942010116094068319299311763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875 : Int) * (1472609490200689173800239748882800031520838522941661542545209232329658273061952777046492231362887808012615944947479376622181677045942010116094068319299311763456 : Int) = (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875 : Int) * 1 * 2945218980401378347600479497765600063041677045883323085090418464659316546123905554092984462725775616025231889894958753244363354091884020232188136638598623526912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2)))) = N3.frac (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875) (1472609490200689173800239748882800031520838522941661542545209232329658273061952777046492231362887808012615944947479376622181677045942010116094068319299311763456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G001082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G001082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G001082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((377085304271 : Int) * 1099511627776 - (754170608541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G001082P04LogUp - q11EdgeS000G001082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754170608541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754170608541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754170608541 : Int) = (1 : Int) * 1099511627776 * (754170608541 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082P04LogUp - q11EdgeS000G001082P04LogDown) / q11EdgeS000G001082P04LogDown) = N3.frac (1) (754170608541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1472609490200689173800239748882800031520838522941661542545209232329658273061952777046492231362887808012615944947479376622181677045942010116094068319299311763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-231988227853919513576152820530346215309568788033572669900642131089460286794941753191375090706364411899187620479676803427797725988590208040 : Int) * 1472609490200689173800239748882800031520838522941661542545209232329658273061952777046492231362887808012615944947479376622181677045942010116094068319299311763456 - (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875 : Int) * 615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769) * (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 : Int) = (-18320869394842518428053048658163086182567131482110315211159762661031176589995413748671506085287641201336088283962574184504633058096438667970816093645532813409555 : Int) * 615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 * 1472609490200689173800239748882800031520838522941661542545209232329658273061952777046492231362887808012615944947479376622181677045942010116094068319299311763456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))))) = N3.frac (-18320869394842518428053048658163086182567131482110315211159762661031176589995413748671506085287641201336088283962574184504633058096438667970816093645532813409555) (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18320869394842518428053048658163086182567131482110315211159762661031176589995413748671506085287641201336088283962574184504633058096438667970816093645532813409555 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048) * (23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 : Int) = (23387741219641497102770355488416978590270353416718802183428193734187067834155492375273269434203236680304550697101163079833589015167956603141530343048491590917979281577507103441 : Int) * 48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))))) + ((q11EdgeS000G001082P04LogK : Rat) * L2.lo)) = N3.frac (23387741219641497102770355488416978590270353416718802183428193734187067834155492375273269434203236680304550697101163079833589015167956603141530343048491590917979281577507103441) (23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1472609490200689173800239748882800031520838522941661542545209232329658273061952777046492231362887808012615944947479376622181677045942010116094068319299311763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-231988227853919513576152820530346215309568788033572669900642131089460286794941753191375090706364411899187620479676803427797725988590208040 : Int) * 1472609490200689173800239748882800031520838522941661542545209232329658273061952777046492231362887808012615944947479376622181677045942010116094068319299311763456 + (993633359570078849562012799408491961567003883247356482668081435805017842905876923657832468854117467189511839706106922021143616805002468069735107421875 : Int) * 615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769) * (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 : Int) = (-18320869329262716696427844587070241421606662018688058916834234804937801826864236116883629123870698256964335449454792763901576204700959958840653201043015723565805 : Int) * 615348865473823856378476454549525969056645964275440133007535779948557168864377439728977555511371367219873067797466373890727576911282529769 * 1472609490200689173800239748882800031520838522941661542545209232329658273061952777046492231362887808012615944947479376622181677045942010116094068319299311763456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))))) = N3.frac (-18320869329262716696427844587070241421606662018688058916834234804937801826864236116883629123870698256964335449454792763901576204700959958840653201043015723565805) (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754170608541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18320869329262716696427844587070241421606662018688058916834234804937801826864236116883629123870698256964335449454792763901576204700959958840653201043015723565805 : Int) * 754170608541 + (1 : Int) * 48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048) * (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 : Int) = (-18320869329198280198072869452418260441904505963540758287183622393027139578113207561237851433952864024170385227354796451094900484715701091750872583076716260016877 : Int) * 48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 * 754170608541 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))))) + ((q11EdgeS000G001082P04LogUp - q11EdgeS000G001082P04LogDown) / q11EdgeS000G001082P04LogDown)) = N3.frac (-18320869329198280198072869452418260441904505963540758287183622393027139578113207561237851433952864024170385227354796451094900484715701091750872583076716260016877) (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18320869329198280198072869452418260441904505963540758287183622393027139578113207561237851433952864024170385227354796451094900484715701091750872583076716260016877 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048) * (23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 : Int) = (23387741250943109112809385292693478923166319632804151135748538473394424608337902613905191248815084586632166217520154325455539749185934897073971816653575402706700465597107854639 : Int) * 48596113176622742735407911713132401040187671257074830903991904666878723011044441642534243634975297664416326183266819428531995342516086333831104254536877288194048 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))))) + ((q11EdgeS000G001082P04LogUp - q11EdgeS000G001082P04LogDown) / q11EdgeS000G001082P04LogDown)) + ((q11EdgeS000G001082P04LogK : Rat) * L2.hi)) = N3.frac (23387741250943109112809385292693478923166319632804151135748538473394424608337902613905191248815084586632166217520154325455539749185934897073971816653575402706700465597107854639) (23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109727837627 : Int) * 23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 ≤ (23387741219641497102770355488416978590270353416718802183428193734187067834155492375273269434203236680304550697101163079833589015167956603141530343048491590917979281577507103441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18491844072878552101361001474501740635004701210770549043368929088044587365304107793715202863176667580720815777020234058545650701082415747040119119086137543927884412616720777216 rfl
  have hInt115 : (23387741219641497102770355488416978590270353416718802183428193734187067834155492375273269434203236680304550697101163079833589015167956603141530343048491590917979281577507103441 : Int) * 1099511627776 < ((1109727837627 : Int)+1) * 23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4680588433979674071757547735632956821444650699379421442314466615690155281411266982426079998044310996137860267094269529430802766532752983615123922208378680072115587383279222783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))))) + ((q11EdgeS000G001082P04LogK : Rat) * L2.lo))) = N3.frac (1109727837627) 1099511627776 := root129_rdn_cert (1109727837627 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109727839114 : Int)-1) * 23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 < (23387741250943109112809385292693478923166319632804151135748538473394424608337902613905191248815084586632166217520154325455539749185934897073971816653575402706700465597107854639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743512052359372239030442221391014663573143838632863725201968113899347371450144146805464190416613565294644240552787402121128635235790810726800644158675918733145051962082852863 rfl
  have hInt119 : (23387741250943109112809385292693478923166319632804151135748538473394424608337902613905191248815084586632166217520154325455539749185934897073971816653575402706700465597107854639 : Int) * 1099511627776 ≤ (1109727839114 : Int) * 23172432506858226173118549210134697456449351910149970485683395703734742646715374776141282861220978576858676044114503587976453467615168730655243041294516224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22428920454498853934088106988743682792876208071517106760481427589835395275265230629335818670804365011564031803561716185855324832379377919928442397135840305266854948037917147136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))))) + ((q11EdgeS000G001082P04LogUp - q11EdgeS000G001082P04LogDown) / q11EdgeS000G001082P04LogDown)) + ((q11EdgeS000G001082P04LogK : Rat) * L2.hi))) = N3.frac (1109727839114) 1099511627776 := root129_rup_cert (1109727839114 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082P04LogPositive.lo = N3.frac (1109727837627) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G001082P04LogPositive.hi = N3.frac (554863919557) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109727837627 : Int) * 1099511627776 = (1109727837627 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))))) + ((q11EdgeS000G001082P04LogK : Rat) * L2.lo))) = q11EdgeS000G001082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109727839114 : Int) * 549755813888 = (554863919557 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082P04LogY * q11EdgeS000G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P04LogY) * q11EdgeS000G001082P04LogP6) / ((1 : Rat) - (q11EdgeS000G001082P04LogY ^ 2))))) + ((q11EdgeS000G001082P04LogUp - q11EdgeS000G001082P04LogDown) / q11EdgeS000G001082P04LogDown)) + ((q11EdgeS000G001082P04LogK : Rat) * L2.hi))) = q11EdgeS000G001082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082P04LogValue : QI := ⟨((1109727837627 : Rat) / 1099511627776), ((554863919557 : Rat) / 549755813888)⟩
theorem q11EdgeS000G001082P04LogValue_exact : logI q11EdgeS000G001082P04LogArgument = q11EdgeS000G001082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082P04LogArgument q11EdgeS000G001082P04LogK q11EdgeS000G001082P04LogPositive q11EdgeS000G001082P04LogValue q11EdgeS000G001082P04LogK_exact q11EdgeS000G001082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P04LogArgument = N3.frac (4286974927993968269488567209134874802743401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (4286974927993968269488567209134874802743401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4286974927993968269488567209134874802743400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P04LogPositive.lo = N3.frac (1109727837627) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082P04LogPositive.hi = N3.frac (554863919557) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G001082P04LogValue.lo = N3.frac (1109727837627) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082P04LogValue.hi = N3.frac (554863919557) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109727837627 : Int) * 1099511627776 = (1109727837627 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082P04LogPositive.lo = q11EdgeS000G001082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554863919557 : Int) * 549755813888 = (554863919557 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G001082P04LogPositive.hi = q11EdgeS000G001082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082P04AtanMagnitude : Rat := ((2070498510598804770451 : Rat) / 3293266175000000000)
def q11EdgeS000G001082P04AtanReduced : Rat := ((3293266175000000000 : Rat) / 2070498510598804770451)
def q11EdgeS000G001082P04AtanRatio : Rat := ((3293266175000000000 : Rat) / 2070498510598804770451)
def q11EdgeS000G001082P04AtanDown : Rat := ((1748846683 : Rat) / 1099511627776)
def q11EdgeS000G001082P04AtanUp : Rat := ((437211671 : Rat) / 274877906944)
def q11EdgeS000G001082P04AtanIndex : Nat := 0
theorem q11EdgeS000G001082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082P04AtanArgument = q11EdgeS000G001082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082P04AtanArgument = N3.frac (2070498510598804770451) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (2070498510598804770451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070498510598804770451 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082P04AtanMagnitude = N3.frac (2070498510598804770451) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070498510598804770451 : Int) * 3293266175000000000 = (2070498510598804770451 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082P04AtanArgument = q11EdgeS000G001082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082P04AtanMagnitude = q11EdgeS000G001082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G001082P04AtanMagnitude = N3.frac (2070498510598804770451) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (2070498510598804770451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2067205244423804770450 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (2070498510598804770451 : Int) = (3293266175000000000 : Int) * 1 * (2070498510598804770451 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082P04AtanMagnitude) = N3.frac (3293266175000000000) (2070498510598804770451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082P04AtanReduced = N3.frac (3293266175000000000) (2070498510598804770451) := rfl
  have hInt14 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 2070498510598804770451 = (3293266175000000000 : Int) * 2070498510598804770451 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082P04AtanMagnitude) = q11EdgeS000G001082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082P04AtanIndex_exact : atIdx q11EdgeS000G001082P04AtanReduced = q11EdgeS000G001082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G001082P04AtanReduced = N3.frac (3293266175000000000) (2070498510598804770451) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2070498510598804770451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070498510598804770450 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 2070498510598804770451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2044152381198804770450 rfl
  have hBridge13 : q11EdgeS000G001082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082P04AtanIndex]
theorem q11EdgeS000G001082P04AtanRatio_exact : (q11EdgeS000G001082P04AtanReduced - (q11EdgeS000G001082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082P04AtanReduced * ((q11EdgeS000G001082P04AtanIndex : Rat) / 4)) = q11EdgeS000G001082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G001082P04AtanReduced = N3.frac (3293266175000000000) (2070498510598804770451) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 2070498510598804770451) * (2070498510598804770451 : Int) = (3293266175000000000 : Int) * 2070498510598804770451 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082P04AtanReduced - ((q11EdgeS000G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (2070498510598804770451) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2070498510598804770451 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082P04AtanReduced * ((q11EdgeS000G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082P04AtanReduced * ((q11EdgeS000G001082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (2070498510598804770451 : Int) = (3293266175000000000 : Int) * 2070498510598804770451 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P04AtanReduced - ((q11EdgeS000G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P04AtanReduced * ((q11EdgeS000G001082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (2070498510598804770451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082P04AtanRatio = N3.frac (3293266175000000000) (2070498510598804770451) := rfl
  have hInt35 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2070498510598804770451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 2070498510598804770451 = (3293266175000000000 : Int) * 2070498510598804770451 := rfl
  have hBridge38 : ((q11EdgeS000G001082P04AtanReduced - ((q11EdgeS000G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P04AtanReduced * ((q11EdgeS000G001082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082P04AtanDown_exact : rdn q11EdgeS000G001082P04AtanRatio = q11EdgeS000G001082P04AtanDown := by
  have hBridge1 : q11EdgeS000G001082P04AtanRatio = N3.frac (3293266175000000000) (2070498510598804770451) := rfl
  have hInt2 : 0 < (2070498510598804770451 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1748846683 : Int) * 2070498510598804770451 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356731210232192235967 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((1748846683 : Int)+1) * 2070498510598804770451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1713767300366612534483 rfl
  have hBridge5 : (rdn q11EdgeS000G001082P04AtanRatio) = N3.frac (1748846683) 1099511627776 := root129_rdn_cert (1748846683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1748846683 : Int) * 1099511627776 = (1748846683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082P04AtanRatio) = q11EdgeS000G001082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082P04AtanUp_exact : rup q11EdgeS000G001082P04AtanRatio = q11EdgeS000G001082P04AtanUp := by
  have hBridge1 : q11EdgeS000G001082P04AtanRatio = N3.frac (3293266175000000000) (2070498510598804770451) := rfl
  have hInt2 : 0 < (2070498510598804770451 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1748846684 : Int)-1) * 2070498510598804770451 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356731210232192235966 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (1748846684 : Int) * 2070498510598804770451 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1713767300366612534484 rfl
  have hBridge5 : (rup q11EdgeS000G001082P04AtanRatio) = N3.frac (1748846684) 1099511627776 := root129_rup_cert (1748846684 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P04AtanUp = N3.frac (437211671) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1748846684 : Int) * 274877906944 = (437211671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082P04AtanRatio) = q11EdgeS000G001082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082P04AtanH0 : Rat := ((8947488282151244726258979420120285120182743186969183080540861642162107834933010429818339803936153152116938800843459070883293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G001082P04AtanH1 : Rat := ((2467061281634704196823616133083538431863244079280599950901583680255750616124840326881516454592085723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G001082P04AtanH2 : Rat := ((1224422803269931637457665921437866149785499161380498912562152714050049424813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G001082P04AtanH3 : Rat := ((144688377392162078414042036029140499493141235498319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G001082P04AtanH4 : Rat := ((13298156489578435160845535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G001082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P04AtanP1 : Rat := ((3058464720640102489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G001082P04AtanP2 : Rat := ((9354206447400140159991107356423995121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G001082P04AtanP3 : Rat := ((28609510408957515231988634658714420475743840536275956169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G001082P04AtanP4 : Rat := ((87501178260582351137744967939898633045062918124222088580842192014631804641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G001082P04AtanP5 : Rat := ((267619266724431809604476298354453585370105422683024258422138482253592663109212508089265851449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G001082P04AtanP6 : Rat := ((818504085840248410455711591031889729850167922187095904540074300790349308563578955822079622615399084975209156561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G001082P04AtanH6_exact : hsum (-q11EdgeS000G001082P04AtanDown ^ 2) 6 0 = q11EdgeS000G001082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge8 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (-3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082P04AtanH5_exact : hsum (-q11EdgeS000G001082P04AtanDown ^ 2) 5 1 = q11EdgeS000G001082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge8 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (-3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3058464720640102489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH6)) = q11EdgeS000G001082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P04AtanDown ^ 2) 5 0 q11EdgeS000G001082P04AtanH6 q11EdgeS000G001082P04AtanH5 q11EdgeS000G001082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a30e51d1b039104d : q11EdgeS000G001082P04AtanH4 = N3.frac (13298156489578435160845535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanH4_exact : hsum (-q11EdgeS000G001082P04AtanDown ^ 2) 4 2 = q11EdgeS000G001082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge8 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (-3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P04AtanH4 = N3.frac (13298156489578435160845535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a30e51d1b039104d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3058464720640102489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3058464720640102489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH5) = N3.frac (-3058464720640102489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3058464720640102489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298156489578435160845535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH5)) = N3.frac (13298156489578435160845535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298156489578435160845535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298156489578435160845535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH5)) = q11EdgeS000G001082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P04AtanDown ^ 2) 4 1 q11EdgeS000G001082P04AtanH5 q11EdgeS000G001082P04AtanH4 q11EdgeS000G001082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_335d5fb6312c5ca3 : q11EdgeS000G001082P04AtanH3 = N3.frac (144688377392162078414042036029140499493141235498319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanH3_exact : hsum (-q11EdgeS000G001082P04AtanDown ^ 2) 3 3 = q11EdgeS000G001082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge8 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (-3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P04AtanH3 = N3.frac (144688377392162078414042036029140499493141235498319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_335d5fb6312c5ca3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P04AtanH4 = N3.frac (13298156489578435160845535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a30e51d1b039104d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3058464720640102489 : Int) * (13298156489578435160845535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-40671942472926874680344253074207542298036615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH4) = N3.frac (-40671942472926874680344253074207542298036615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-40671942472926874680344253074207542298036615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688377392162078414042036029140499493141235498319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH4)) = N3.frac (144688377392162078414042036029140499493141235498319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688377392162078414042036029140499493141235498319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688377392162078414042036029140499493141235498319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH4)) = q11EdgeS000G001082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P04AtanDown ^ 2) 3 2 q11EdgeS000G001082P04AtanH4 q11EdgeS000G001082P04AtanH3 q11EdgeS000G001082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d9283df021528c11 : q11EdgeS000G001082P04AtanH2 = N3.frac (1224422803269931637457665921437866149785499161380498912562152714050049424813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanH2_exact : hsum (-q11EdgeS000G001082P04AtanDown ^ 2) 2 4 = q11EdgeS000G001082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge8 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (-3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P04AtanH2 = N3.frac (1224422803269931637457665921437866149785499161380498912562152714050049424813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9283df021528c11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P04AtanH3 = N3.frac (144688377392162078414042036029140499493141235498319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_335d5fb6312c5ca3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3058464720640102489 : Int) * (144688377392162078414042036029140499493141235498319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-442524297740588711849315395276336589435830861005083224076689147215991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH3) = N3.frac (-442524297740588711849315395276336589435830861005083224076689147215991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-442524297740588711849315395276336589435830861005083224076689147215991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224422803269931637457665921437866149785499161380498912562152714050049424813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH3)) = N3.frac (1224422803269931637457665921437866149785499161380498912562152714050049424813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224422803269931637457665921437866149785499161380498912562152714050049424813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224422803269931637457665921437866149785499161380498912562152714050049424813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH3)) = q11EdgeS000G001082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P04AtanDown ^ 2) 2 3 q11EdgeS000G001082P04AtanH3 q11EdgeS000G001082P04AtanH2 q11EdgeS000G001082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_44f1148c94087f38 : q11EdgeS000G001082P04AtanH1 = N3.frac (2467061281634704196823616133083538431863244079280599950901583680255750616124840326881516454592085723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanH1_exact : hsum (-q11EdgeS000G001082P04AtanDown ^ 2) 1 5 = q11EdgeS000G001082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge8 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (-3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P04AtanH1 = N3.frac (2467061281634704196823616133083538431863244079280599950901583680255750616124840326881516454592085723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44f1148c94087f38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P04AtanH2 = N3.frac (1224422803269931637457665921437866149785499161380498912562152714050049424813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9283df021528c11
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3058464720640102489 : Int) * (1224422803269931637457665921437866149785499161380498912562152714050049424813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3744853946948342633937542294260502879644041333998387249376778913167151799508395004755819659557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH2) = N3.frac (-3744853946948342633937542294260502879644041333998387249376778913167151799508395004755819659557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3744853946948342633937542294260502879644041333998387249376778913167151799508395004755819659557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467061281634704196823616133083538431863244079280599950901583680255750616124840326881516454592085723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH2)) = N3.frac (2467061281634704196823616133083538431863244079280599950901583680255750616124840326881516454592085723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467061281634704196823616133083538431863244079280599950901583680255750616124840326881516454592085723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467061281634704196823616133083538431863244079280599950901583680255750616124840326881516454592085723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH2)) = q11EdgeS000G001082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P04AtanDown ^ 2) 1 4 q11EdgeS000G001082P04AtanH2 q11EdgeS000G001082P04AtanH1 q11EdgeS000G001082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b1da0272b18655b : q11EdgeS000G001082P04AtanH0 = N3.frac (8947488282151244726258979420120285120182743186969183080540861642162107834933010429818339803936153152116938800843459070883293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanH0_exact : hsum (-q11EdgeS000G001082P04AtanDown ^ 2) 0 6 = q11EdgeS000G001082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge8 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (-3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P04AtanH0 = N3.frac (8947488282151244726258979420120285120182743186969183080540861642162107834933010429818339803936153152116938800843459070883293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b1da0272b18655b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P04AtanH1 = N3.frac (2467061281634704196823616133083538431863244079280599950901583680255750616124840326881516454592085723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44f1148c94087f38
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3058464720640102489 : Int) * (2467061281634704196823616133083538431863244079280599950901583680255750616124840326881516454592085723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7545419893536898780510870151024369687385184076391417373028251236175355344309573381345179524433808465690042110993664547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH1) = N3.frac (-7545419893536898780510870151024369687385184076391417373028251236175355344309573381345179524433808465690042110993664547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7545419893536898780510870151024369687385184076391417373028251236175355344309573381345179524433808465690042110993664547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947488282151244726258979420120285120182743186969183080540861642162107834933010429818339803936153152116938800843459070883293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH1)) = N3.frac (8947488282151244726258979420120285120182743186969183080540861642162107834933010429818339803936153152116938800843459070883293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947488282151244726258979420120285120182743186969183080540861642162107834933010429818339803936153152116938800843459070883293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947488282151244726258979420120285120182743186969183080540861642162107834933010429818339803936153152116938800843459070883293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P04AtanDown ^ 2)) * q11EdgeS000G001082P04AtanH1)) = q11EdgeS000G001082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P04AtanDown ^ 2) 0 5 q11EdgeS000G001082P04AtanH1 q11EdgeS000G001082P04AtanH0 q11EdgeS000G001082P04AtanH1_exact hBridge33
theorem q11EdgeS000G001082P04AtanP0_exact : (q11EdgeS000G001082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc75248b89d03eb6 : q11EdgeS000G001082P04AtanP1 = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanP1_exact : (q11EdgeS000G001082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G001082P04AtanP1 = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc75248b89d03eb6
  have hBridge2 : q11EdgeS000G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge10 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3058464720640102489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P04AtanP0 * (q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3058464720640102489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3058464720640102489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P04AtanP0 * (q11EdgeS000G001082P04AtanDown ^ 2)) = q11EdgeS000G001082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04AtanDown ^ 2) 0 q11EdgeS000G001082P04AtanP0 q11EdgeS000G001082P04AtanP1 q11EdgeS000G001082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb40463616bc97f8 : q11EdgeS000G001082P04AtanP2 = N3.frac (9354206447400140159991107356423995121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanP2_exact : (q11EdgeS000G001082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G001082P04AtanP2 = N3.frac (9354206447400140159991107356423995121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb40463616bc97f8
  have hBridge2 : q11EdgeS000G001082P04AtanP1 = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc75248b89d03eb6
  have hBridge3 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge10 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3058464720640102489 : Int) * (3058464720640102489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9354206447400140159991107356423995121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P04AtanP1 * (q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (9354206447400140159991107356423995121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9354206447400140159991107356423995121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9354206447400140159991107356423995121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P04AtanP1 * (q11EdgeS000G001082P04AtanDown ^ 2)) = q11EdgeS000G001082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04AtanDown ^ 2) 1 q11EdgeS000G001082P04AtanP1 q11EdgeS000G001082P04AtanP2 q11EdgeS000G001082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82e28ef8109e4e1c : q11EdgeS000G001082P04AtanP3 = N3.frac (28609510408957515231988634658714420475743840536275956169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanP3_exact : (q11EdgeS000G001082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G001082P04AtanP3 = N3.frac (28609510408957515231988634658714420475743840536275956169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82e28ef8109e4e1c
  have hBridge2 : q11EdgeS000G001082P04AtanP2 = N3.frac (9354206447400140159991107356423995121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb40463616bc97f8
  have hBridge3 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge10 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9354206447400140159991107356423995121 : Int) * (3058464720640102489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28609510408957515231988634658714420475743840536275956169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P04AtanP2 * (q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (28609510408957515231988634658714420475743840536275956169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28609510408957515231988634658714420475743840536275956169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28609510408957515231988634658714420475743840536275956169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P04AtanP2 * (q11EdgeS000G001082P04AtanDown ^ 2)) = q11EdgeS000G001082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04AtanDown ^ 2) 2 q11EdgeS000G001082P04AtanP2 q11EdgeS000G001082P04AtanP3 q11EdgeS000G001082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b3a3eb7e7d7ca9a : q11EdgeS000G001082P04AtanP4 = N3.frac (87501178260582351137744967939898633045062918124222088580842192014631804641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanP4_exact : (q11EdgeS000G001082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G001082P04AtanP4 = N3.frac (87501178260582351137744967939898633045062918124222088580842192014631804641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b3a3eb7e7d7ca9a
  have hBridge2 : q11EdgeS000G001082P04AtanP3 = N3.frac (28609510408957515231988634658714420475743840536275956169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82e28ef8109e4e1c
  have hBridge3 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge10 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28609510408957515231988634658714420475743840536275956169 : Int) * (3058464720640102489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (87501178260582351137744967939898633045062918124222088580842192014631804641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P04AtanP3 * (q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (87501178260582351137744967939898633045062918124222088580842192014631804641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87501178260582351137744967939898633045062918124222088580842192014631804641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (87501178260582351137744967939898633045062918124222088580842192014631804641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P04AtanP3 * (q11EdgeS000G001082P04AtanDown ^ 2)) = q11EdgeS000G001082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04AtanDown ^ 2) 3 q11EdgeS000G001082P04AtanP3 q11EdgeS000G001082P04AtanP4 q11EdgeS000G001082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3bfce846dd723a0f : q11EdgeS000G001082P04AtanP5 = N3.frac (267619266724431809604476298354453585370105422683024258422138482253592663109212508089265851449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanP5_exact : (q11EdgeS000G001082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G001082P04AtanP5 = N3.frac (267619266724431809604476298354453585370105422683024258422138482253592663109212508089265851449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3bfce846dd723a0f
  have hBridge2 : q11EdgeS000G001082P04AtanP4 = N3.frac (87501178260582351137744967939898633045062918124222088580842192014631804641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b3a3eb7e7d7ca9a
  have hBridge3 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge10 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87501178260582351137744967939898633045062918124222088580842192014631804641 : Int) * (3058464720640102489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (267619266724431809604476298354453585370105422683024258422138482253592663109212508089265851449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P04AtanP4 * (q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (267619266724431809604476298354453585370105422683024258422138482253592663109212508089265851449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267619266724431809604476298354453585370105422683024258422138482253592663109212508089265851449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (267619266724431809604476298354453585370105422683024258422138482253592663109212508089265851449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P04AtanP4 * (q11EdgeS000G001082P04AtanDown ^ 2)) = q11EdgeS000G001082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04AtanDown ^ 2) 4 q11EdgeS000G001082P04AtanP4 q11EdgeS000G001082P04AtanP5 q11EdgeS000G001082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_18dba776fa630d98 : q11EdgeS000G001082P04AtanP6 = N3.frac (818504085840248410455711591031889729850167922187095904540074300790349308563578955822079622615399084975209156561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanP6_exact : (q11EdgeS000G001082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G001082P04AtanP6 = N3.frac (818504085840248410455711591031889729850167922187095904540074300790349308563578955822079622615399084975209156561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18dba776fa630d98
  have hBridge2 : q11EdgeS000G001082P04AtanP5 = N3.frac (267619266724431809604476298354453585370105422683024258422138482253592663109212508089265851449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3bfce846dd723a0f
  have hBridge3 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1748846683 : Int) * (1748846683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3058464720640102489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P04AtanDown ^ 2) = (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanDown) := pow_two q11EdgeS000G001082P04AtanDown
  have hBridge10 : (q11EdgeS000G001082P04AtanDown ^ 2) = N3.frac (3058464720640102489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267619266724431809604476298354453585370105422683024258422138482253592663109212508089265851449 : Int) * (3058464720640102489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (818504085840248410455711591031889729850167922187095904540074300790349308563578955822079622615399084975209156561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P04AtanP5 * (q11EdgeS000G001082P04AtanDown ^ 2)) = N3.frac (818504085840248410455711591031889729850167922187095904540074300790349308563578955822079622615399084975209156561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (818504085840248410455711591031889729850167922187095904540074300790349308563578955822079622615399084975209156561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (818504085840248410455711591031889729850167922187095904540074300790349308563578955822079622615399084975209156561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P04AtanP5 * (q11EdgeS000G001082P04AtanDown ^ 2)) = q11EdgeS000G001082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P04AtanDown ^ 2) 5 q11EdgeS000G001082P04AtanP5 q11EdgeS000G001082P04AtanP6 q11EdgeS000G001082P04AtanP5_exact hBridge19
def q11EdgeS000G001082P04AtanSeries : QI := ⟨((245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Rat) / (45045 * 2 ^ 520)), ((245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G001082P04AtanShifted : QI := ⟨((245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Rat) / (45045 * 2 ^ 520)), ((245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G001082P04AtanPositive : QI := ⟨((4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G001082P04AtanValue : QI := ⟨((1725359980969 : Rat) / 1099511627776), ((1725359980971 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f25c0ff76d9b8591 : q11EdgeS000G001082P04AtanSeries.lo = N3.frac (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00f3959c0fa03963 : q11EdgeS000G001082P04AtanSeries.hi = N3.frac (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanSeries_exact : atser q11EdgeS000G001082P04AtanRatio = q11EdgeS000G001082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082P04AtanRatio q11EdgeS000G001082P04AtanDown q11EdgeS000G001082P04AtanUp q11EdgeS000G001082P04AtanH0 q11EdgeS000G001082P04AtanP6 q11EdgeS000G001082P04AtanSeries
    q11EdgeS000G001082P04AtanDown_exact q11EdgeS000G001082P04AtanUp_exact q11EdgeS000G001082P04AtanH0_exact q11EdgeS000G001082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P04AtanDown = N3.frac (1748846683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082P04AtanUp = N3.frac (437211671) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G001082P04AtanH0 = N3.frac (8947488282151244726258979420120285120182743186969183080540861642162107834933010429818339803936153152116938800843459070883293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b1da0272b18655b
  have hBridge7 : q11EdgeS000G001082P04AtanP6 = N3.frac (818504085840248410455711591031889729850167922187095904540074300790349308563578955822079622615399084975209156561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18dba776fa630d98
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1748846683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1748846683 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1748846683 : Int) * (8947488282151244726258979420120285120182743186969183080540861642162107834933010429818339803936153152116938800843459070883293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (15647785203421572443839259157842624093445846776371904653623607728857135235410906817392207858680611783859702849969080998360508843167119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanH0) = N3.frac (15647785203421572443839259157842624093445846776371904653623607728857135235410906817392207858680611783859702849969080998360508843167119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1748846683 : Int) * (818504085840248410455711591031889729850167922187095904540074300790349308563578955822079622615399084975209156561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1431438155543665700521493734380772901270232257709904778057793581510746666692758551498047486172832474480129670682932537163 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanP6) = N3.frac (1431438155543665700521493734380772901270232257709904778057793581510746666692758551498047486172832474480129670682932537163) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1431438155543665700521493734380772901270232257709904778057793581510746666692758551498047486172832474480129670682932537163 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1431438155543665700521493734380772901270232257709904778057793581510746666692758551498047486172832474480129670682932537163 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanP6) / (13 : Rat)) = N3.frac (1431438155543665700521493734380772901270232257709904778057793581510746666692758551498047486172832474480129670682932537163) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((15647785203421572443839259157842624093445846776371904653623607728857135235410906817392207858680611783859702849969080998360508843167119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1431438155543665700521493734380772901270232257709904778057793581510746666692758551498047486172832474480129670682932537163 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanH0) - ((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanP6) / (13 : Rat))) = N3.frac (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((15647785203421572443839259157842624093445846776371904653623607728857135235410906817392207858680611783859702849969080998360508843167119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1431438155543665700521493734380772901270232257709904778057793581510746666692758551498047486172832474480129670682932537163 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (245921150178601187868431376776469613460295140427107846058777726390631874288914484668195442274274356195291677382769890980129717216573047074658825557268403820067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanH0) + ((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanP6) / (13 : Rat))) = N3.frac (245921150178601187868431376776469613460295140427107846058777726390631874288914484668195442274274356195291677382769890980129717216573047074658825557268403820067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((437211671 : Int) * 1099511627776 - (1748846683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G001082P04AtanUp - q11EdgeS000G001082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((245921150178601187868431376776469613460295140427107846058777726390631874288914484668195442274274356195291677382769890980129717216573047074658825557268403820067 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanH0) + ((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P04AtanUp - q11EdgeS000G001082P04AtanDown)) = N3.frac (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082P04AtanSeries.lo = N3.frac (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f25c0ff76d9b8591
  have hBridge52 : q11EdgeS000G001082P04AtanSeries.hi = N3.frac (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00f3959c0fa03963
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanH0) - ((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanP6) / (13 : Rat))) = q11EdgeS000G001082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanH0) + ((q11EdgeS000G001082P04AtanDown * q11EdgeS000G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P04AtanUp - q11EdgeS000G001082P04AtanDown)) = q11EdgeS000G001082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4844bec7a11197cc : q11EdgeS000G001082P04AtanShifted.lo = N3.frac (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4eba2d277506896c : q11EdgeS000G001082P04AtanShifted.hi = N3.frac (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanShifted_exact : atanS q11EdgeS000G001082P04AtanReduced = q11EdgeS000G001082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082P04AtanReduced q11EdgeS000G001082P04AtanRatio q11EdgeS000G001082P04AtanIndex q11EdgeS000G001082P04AtanSeries q11EdgeS000G001082P04AtanShifted
    q11EdgeS000G001082P04AtanIndex_exact q11EdgeS000G001082P04AtanRatio_exact q11EdgeS000G001082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P04AtanSeries.lo = N3.frac (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f25c0ff76d9b8591
  have hBridge5 : q11EdgeS000G001082P04AtanSeries.hi = N3.frac (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00f3959c0fa03963
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082P04AtanSeries.lo) = N3.frac (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082P04AtanSeries.hi) = N3.frac (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082P04AtanShifted.lo = N3.frac (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4844bec7a11197cc
  have hBridge17 : q11EdgeS000G001082P04AtanShifted.hi = N3.frac (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eba2d277506896c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082P04AtanSeries.lo) = q11EdgeS000G001082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082P04AtanSeries.hi) = q11EdgeS000G001082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b4b8795c37542edf : q11EdgeS000G001082P04AtanPositive.lo = N3.frac (4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_161856a96dbe5be5 : q11EdgeS000G001082P04AtanPositive.hi = N3.frac (4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P04AtanPositive_exact : atanP q11EdgeS000G001082P04AtanMagnitude = q11EdgeS000G001082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082P04AtanMagnitude q11EdgeS000G001082P04AtanReduced q11EdgeS000G001082P04AtanShifted q11EdgeS000G001082P04AtanPositive
    q11EdgeS000G001082P04AtanReduced_exact q11EdgeS000G001082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P04AtanMagnitude = N3.frac (2070498510598804770451) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (2070498510598804770451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2067205244423804770450 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082P04AtanShifted.lo = N3.frac (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4844bec7a11197cc
  have hBridge24 : q11EdgeS000G001082P04AtanShifted.hi = N3.frac (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eba2d277506896c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (245921150319220351317415246839053660676328316669553449395121351881082599535239354643331784632593544607786673223664295092493478544898501139132366368890244797987 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P04AtanShifted.hi) = N3.frac (4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (245921150178601187868431376776469603540428722509504541444826147131875668486204938738555330333764836325817277201953129098660638038843998927360207724545921280477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P04AtanShifted.lo) = N3.frac (4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082P04AtanPositive.lo = N3.frac (4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4b8795c37542edf
  have hBridge46 : q11EdgeS000G001082P04AtanPositive.hi = N3.frac (4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_161856a96dbe5be5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P04AtanShifted.hi) = q11EdgeS000G001082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P04AtanShifted.lo) = q11EdgeS000G001082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082P04AtanValue_exact : atanI q11EdgeS000G001082P04AtanArgument = q11EdgeS000G001082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082P04AtanArgument q11EdgeS000G001082P04AtanMagnitude q11EdgeS000G001082P04AtanPositive q11EdgeS000G001082P04AtanValue
    q11EdgeS000G001082P04AtanMagnitude_exact q11EdgeS000G001082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P04AtanArgument = N3.frac (2070498510598804770451) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (2070498510598804770451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070498510598804770451 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P04AtanPositive.lo = N3.frac (4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4b8795c37542edf
  have hBridge10 : q11EdgeS000G001082P04AtanPositive.hi = N3.frac (4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_161856a96dbe5be5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725359980969 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1828915428415708413167213629249358479936175566880651725887325153754322130625272098294824262987341952556449086426799867130855384216097899251931916785867700160112748749737951232 rfl
  have hInt13 : (4627584021993688963644331746530281579266663381697564788327069684178344334623881108211782152510089440347998613772422480929384453196604574500977708467361282194213894499407718057 : Int) * 1099511627776 < ((1725359980969 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1120082170237925797527668968622625596295797252399545342958172039763484806555699208199513763189065102620784727303719000841348442206090251349811753719401138239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G001082P04AtanPositive.lo) = N3.frac (1725359980969) 1099511627776 := root129_rdn_cert (1725359980969 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725359980971 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1828915444627994163183076322380092026920755848281070084856702877911844208743656204365232158602116741880432517384721284047139569684127116660807372173841262265878453218101428223 rfl
  have hInt17 : (4627584021996371061350593303090112098822027969441259137647100840479587065936908841675113535948947420131087701135774287895521645376716033095061066440802642936188791745977030999 : Int) * 1099511627776 ≤ (1725359980971 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1120082154025640047511806275491892049311216970999126983988794315605962728437315102129105867574290313296801296345797583925064256738061033940936298331427576134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G001082P04AtanPositive.hi) = N3.frac (1725359980971) 1099511627776 := root129_rup_cert (1725359980971 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082P04AtanValue.lo = N3.frac (1725359980969) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082P04AtanValue.hi = N3.frac (1725359980971) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725359980969 : Int) * 1099511627776 = (1725359980969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082P04AtanPositive.lo) = q11EdgeS000G001082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725359980971 : Int) * 1099511627776 = (1725359980971 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082P04AtanPositive.hi) = q11EdgeS000G001082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082P04 : EV := ⟨⟨((-448803486173 : Rat) / 549755813888), ((-897606971113 : Rat) / 1099511627776)⟩, ⟨((1109727837627 : Rat) / 2199023255552), ((554863919557 : Rat) / 1099511627776)⟩, ⟨((1725359980969 : Rat) / 1099511627776), ((1725359980971 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082P04AtU_exact : edge q11EdgeS000G001082P04U q11EdgeS000G001082Y = q11EdgeS000G001082P04 := by
  refine q11Edge082_exact q11EdgeS000G001082P04U q11EdgeS000G001082Y q11EdgeS000G001082P04LogArgument q11EdgeS000G001082P04AtanArgument q11EdgeS000G001082P04LogValue q11EdgeS000G001082P04AtanValue q11EdgeS000G001082P04
    q11EdgeS000G001082P04LogArgument_exact q11EdgeS000G001082P04AtanArgument_exact q11EdgeS000G001082P04LogValue_exact q11EdgeS000G001082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P04U = N3.frac (2070498510598804770451) (1250001654522545245000) := rfl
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
  have hInt17 : 0 < (1250001654522545245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250001654522545244999 rfl
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (2070498510598804770451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070498510598804770451 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082P04LogValue.lo = N3.frac (1109727837627) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082P04LogValue.hi = N3.frac (554863919557) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109727837627 : Int) * (2199023255552 : Int) = (1109727837627 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.lo) = N3.frac (1109727837627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554863919557 : Int) * (1099511627776 : Int) = (554863919557 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.hi) = N3.frac (554863919557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082P04AtanValue.lo = N3.frac (1725359980969) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082P04AtanValue.hi = N3.frac (1725359980971) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109727837627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089295417925 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089295417925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109951308310942153153644698009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2070498510598804770451 : Int) * (-1089295417925 : Int) * (109951308310942153153644698009600 : Int) = (-90215381616632603377356229429367 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.lo) - (1 : Rat))) = N3.frac (-90215381616632603377356229429367) (109951308310942153153644698009600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1725359980969 : Int) * (4294972980896177857564246016 : Int) = (17756467703199535698671875 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082P04AtanValue.lo) = N3.frac (17756467703199535698671875) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109951308310942153153644698009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109951308310942153153644698009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-90215381616632603377356229429367 : Int) * 4294972980896177857564246016 + (17756467703199535698671875 : Int) * 109951308310942153153644698009600) * (109951308310942153153644698009600 : Int) = (-89760816043430695263470229429367 : Int) * 109951308310942153153644698009600 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P04AtanValue.lo)) = N3.frac (-89760816043430695263470229429367) (109951308310942153153644698009600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554863919557 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544647708219 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544647708219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2070498510598804770451 : Int) * (-544647708219 : Int) * (1374391353886776914420558725120000 : Int) = (-1127692268668491899586741521036769 : Int) * 1250001654522545245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1127692268668491899586741521036769) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1725359980971 : Int) * (4294972980896177857564246016 : Int) = (17756467703220118612265625 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082P04AtanValue.hi) = N3.frac (17756467703220118612265625) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1127692268668491899586741521036769 : Int) * 4294972980896177857564246016 + (17756467703220118612265625 : Int) * 1374391353886776914420558725120000) * (1374391353886776914420558725120000 : Int) = (-1122010199003461461630816521036769 : Int) * 1374391353886776914420558725120000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P04AtanValue.hi)) = N3.frac (-1122010199003461461630816521036769) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109951308310942153153644698009600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-897606972346 : Int) * 109951308310942153153644698009600 ≤ (-89760816043430695263470229429367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51793574407687985013058655223808 rfl
  have hInt80 : (-89760816043430695263470229429367 : Int) * 1099511627776 < ((-897606972346 : Int)+1) * 109951308310942153153644698009600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58157733903254168140586042785791 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P04AtanValue.lo))) = N3.frac (-897606972346) 1099511627776 := root129_rdn_cert (-897606972346 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374391353886776914420558725120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-897606971113 : Int)-1) * 1374391353886776914420558725120000 < (-1122010199003461461630816521036769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9912712673265017397275845984255 rfl
  have hInt84 : (-1122010199003461461630816521036769 : Int) * 1099511627776 ≤ (-897606971113 : Int) * 1374391353886776914420558725120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1364478641213511897023282879135744 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P04AtanValue.hi))) = N3.frac (-897606971113) 1099511627776 := root129_rup_cert (-897606971113 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082P04.g.lo = N3.frac (-448803486173) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-897606972346 : Int) * 549755813888 = (-448803486173 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P04AtanValue.lo))) = q11EdgeS000G001082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082P04.g.hi = N3.frac (-897606971113) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-897606971113 : Int) * 1099511627776 = (-897606971113 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P04AtanValue.hi))) = q11EdgeS000G001082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082P04.l.lo = N3.frac (1109727837627) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109727837627 : Int) * 2199023255552 = (1109727837627 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.lo) = q11EdgeS000G001082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082P04.l.hi = N3.frac (554863919557) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554863919557 : Int) * 1099511627776 = (554863919557 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P04LogValue.hi) = q11EdgeS000G001082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082P04.a.lo = N3.frac (1725359980969) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725359980969 : Int) * 1099511627776 = (1725359980969 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082P04AtanValue.lo = q11EdgeS000G001082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082P04.a.hi = N3.frac (1725359980971) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725359980971 : Int) * 1099511627776 = (1725359980971 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082P04AtanValue.hi = q11EdgeS000G001082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082P04_exact : edge (q11EdgeS000G001082X - pinnedEdge 4) q11EdgeS000G001082Y = q11EdgeS000G001082P04 := by
  rw [q11EdgeS000G001082P04U_exact]
  exact q11EdgeS000G001082P04AtU_exact

end Li2Lean.P0.Q11Data
end
