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
def q11EdgeS000G001082P00U : Rat := ((2695499337860077392951 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082P00LogArgument : Rat := ((7265727526006215053806576068839388864488401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082P00AtanArgument : Rat := ((2695499337860077392951 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082P00U_exact : q11EdgeS000G001082X - pinnedEdge 0 = q11EdgeS000G001082P00U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 32 - (8 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (2695499337860077392951 : Int) * 1250001654522545245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G001082X - pinnedEdge 0) = N3.frac (2695499337860077392951) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082P00U = N3.frac (2695499337860077392951) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695499337860077392951 : Int) * 1250001654522545245000 = (2695499337860077392951 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X - pinnedEdge 0) = q11EdgeS000G001082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082P00LogArgument_exact : q11EdgeS000G001082P00U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082P00LogArgument := by
  have hBridge1 : q11EdgeS000G001082P00U = N3.frac (2695499337860077392951) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695499337860077392951 : Int) * (2695499337860077392951 : Int) * (1562504136309100557352723993072110025000000 : Int) = (7265716680404115654675951068839388864488401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082P00U * q11EdgeS000G001082P00U) = N3.frac (7265716680404115654675951068839388864488401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00U ^ 2) = (q11EdgeS000G001082P00U * q11EdgeS000G001082P00U) := pow_two q11EdgeS000G001082P00U
  have hBridge8 : (q11EdgeS000G001082P00U ^ 2) = N3.frac (7265716680404115654675951068839388864488401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7265716680404115654675951068839388864488401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (7265727526006215053806576068839388864488401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082P00U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (7265727526006215053806576068839388864488401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082P00LogArgument = N3.frac (7265727526006215053806576068839388864488401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7265727526006215053806576068839388864488401 : Int) * 1562504136309100557352723993072110025000000 = (7265727526006215053806576068839388864488401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082P00U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082P00AtanArgument_exact : q11EdgeS000G001082P00U / q11EdgeS000G001082Y = q11EdgeS000G001082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G001082P00U = N3.frac (2695499337860077392951) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695499337860077392951 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (2695499337860077392951 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082P00U / q11EdgeS000G001082Y) = N3.frac (2695499337860077392951) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082P00AtanArgument = N3.frac (2695499337860077392951) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2695499337860077392951 : Int) * 3293266175000000000 = (2695499337860077392951 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082P00U / q11EdgeS000G001082Y) = q11EdgeS000G001082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082P00LogK : Int := 2
def q11EdgeS000G001082P00LogDown : Rat := ((319549230041 : Rat) / 274877906944)
def q11EdgeS000G001082P00LogUp : Rat := ((1278196920165 : Rat) / 1099511627776)
def q11EdgeS000G001082P00LogY : Rat := ((44671323097 : Rat) / 594427136985)
theorem q11EdgeS000G001082P00LogK_exact : logRed q11EdgeS000G001082P00LogArgument = q11EdgeS000G001082P00LogK := by
  have hBridge1 : q11EdgeS000G001082P00LogArgument = N3.frac (7265727526006215053806576068839388864488401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-188797675242800581455023984903709508928399 : Int) * 7265727526006215053806576068839388864488401 + (877919254087806763391207174328586375150755 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082P00LogArgument.num = (7265727526006215053806576068839388864488401 : Int) ∧ q11EdgeS000G001082P00LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (-188797675242800581455023984903709508928399) (877919254087806763391207174328586375150755) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7265727526006215053806576068839388864488401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7265727526006215053806576068839388864488401 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7265727526006215053806576068839388864488401 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562504136309100557352723993072110025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562504136309100557352723993072110025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562504136309100557352723993072110025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250016545236402229410895972288440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7265727526006215053806576068839388864488401 : Int) * 1 * (6250016545236402229410895972288440100000000 : Int) = (7265727526006215053806576068839388864488401 : Int) * 1562504136309100557352723993072110025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082P00LogArgument / pow2z (2 : Int)) = N3.frac (7265727526006215053806576068839388864488401) (6250016545236402229410895972288440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6250016545236402229410895972288440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250016545236402229410895972288440099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7265727526006215053806576068839388864488401 : Int) * 3 ≤ (4 : Int) * 6250016545236402229410895972288440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3202883602926963756223855682635593806534797 rfl
  have hBridge42 : (q11EdgeS000G001082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6250016545236402229410895972288440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250016545236402229410895972288440099999999 rfl
  have hInt45 : (2 : Int) * 6250016545236402229410895972288440100000000 ≤ (7265727526006215053806576068839388864488401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9297149487545840702597936261941286393465203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G001082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G001082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7265727526006215053806576068839388864488401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G001082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G001082P00LogDown_exact : rdn (q11EdgeS000G001082P00LogArgument / pow2z q11EdgeS000G001082P00LogK) = q11EdgeS000G001082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P00LogArgument = N3.frac (7265727526006215053806576068839388864488401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250016545236402229410895972288440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7265727526006215053806576068839388864488401 : Int) * 1 * (6250016545236402229410895972288440100000000 : Int) = (7265727526006215053806576068839388864488401 : Int) * 1562504136309100557352723993072110025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P00LogArgument / pow2z q11EdgeS000G001082P00LogK) = N3.frac (7265727526006215053806576068839388864488401) (6250016545236402229410895972288440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250016545236402229410895972288440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278196920164 : Int) * 6250016545236402229410895972288440100000000 ≤ (7265727526006215053806576068839388864488401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 770171170673266659887054618893888581426176 rfl
  have hInt18 : (7265727526006215053806576068839388864488401 : Int) * 1099511627776 < ((1278196920164 : Int)+1) * 6250016545236402229410895972288440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5479845374563135569523841353394551518573823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082P00LogArgument / pow2z q11EdgeS000G001082P00LogK)) = N3.frac (1278196920164) 1099511627776 := root129_rdn_cert (1278196920164 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P00LogDown = N3.frac (319549230041) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278196920164 : Int) * 274877906944 = (319549230041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082P00LogArgument / pow2z q11EdgeS000G001082P00LogK)) = q11EdgeS000G001082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P00LogUp_exact : rup (q11EdgeS000G001082P00LogArgument / pow2z q11EdgeS000G001082P00LogK) = q11EdgeS000G001082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P00LogArgument = N3.frac (7265727526006215053806576068839388864488401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250016545236402229410895972288440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7265727526006215053806576068839388864488401 : Int) * 1 * (6250016545236402229410895972288440100000000 : Int) = (7265727526006215053806576068839388864488401 : Int) * 1562504136309100557352723993072110025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P00LogArgument / pow2z q11EdgeS000G001082P00LogK) = N3.frac (7265727526006215053806576068839388864488401) (6250016545236402229410895972288440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250016545236402229410895972288440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278196920165 : Int)-1) * 6250016545236402229410895972288440100000000 < (7265727526006215053806576068839388864488401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770171170673266659887054618893888581426175 rfl
  have hInt18 : (7265727526006215053806576068839388864488401 : Int) * 1099511627776 ≤ (1278196920165 : Int) * 6250016545236402229410895972288440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5479845374563135569523841353394551518573824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082P00LogArgument / pow2z q11EdgeS000G001082P00LogK)) = N3.frac (1278196920165) 1099511627776 := root129_rup_cert (1278196920165 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P00LogUp = N3.frac (1278196920165) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278196920165 : Int) * 1099511627776 = (1278196920165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082P00LogArgument / pow2z q11EdgeS000G001082P00LogK)) = q11EdgeS000G001082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P00LogY_exact : logCoordinate q11EdgeS000G001082P00LogDown = q11EdgeS000G001082P00LogY := by
  have hBridge1 : q11EdgeS000G001082P00LogDown = N3.frac (319549230041) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319549230041 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44671323097 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082P00LogDown - (1 : Rat)) = N3.frac (44671323097) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319549230041 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594427136985 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082P00LogDown + (1 : Rat)) = N3.frac (594427136985) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44671323097 : Int) * 274877906944 * (594427136985 : Int) = (44671323097 : Int) * 274877906944 * (594427136985 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082P00LogDown - (1 : Rat)) / (q11EdgeS000G001082P00LogDown + (1 : Rat))) = N3.frac (44671323097) (594427136985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082P00LogDown = ((q11EdgeS000G001082P00LogDown - (1 : Rat)) / (q11EdgeS000G001082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082P00LogDown = N3.frac (44671323097) (594427136985) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt23 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44671323097 : Int) * 594427136985 = (44671323097 : Int) * 594427136985 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082P00LogDown = q11EdgeS000G001082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082P00LogH0 : Rat := ((424909633717339480736386815200015406674446937121576496907434797561138978349337581144203593605884780990412364653564962268 : Rat) / 424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125)
def q11EdgeS000G001082P00LogH1 : Rat := ((401451946685634897389753491404686170919346931380379679991597362706073055098773696393731547382927 : Rat) / 1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125)
def q11EdgeS000G001082P00LogH2 : Rat := ((682132265760737666952388907265537175266536663587034135560530088398984928 : Rat) / 3396897885840457433905236415836731912892298076017802525875806865120828125)
def q11EdgeS000G001082P00LogH3 : Rat := ((1379429316025750458039122390910061648229108366167 : Rat) / 9613582026629511094468092038130991702268642398125)
def q11EdgeS000G001082P00LogH4 : Rat := ((433859952999016954981684 : Rat) / 3886779833026023503792475)
def q11EdgeS000G001082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P00LogP1 : Rat := ((1995527107236565671409 : Rat) / 353343621184183954890225)
def q11EdgeS000G001082P00LogP2 : Rat := ((3982128435715935868820592084415190960045281 : Rat) / 124851714631552092135949247248454437691800550625)
def q11EdgeS000G001082P00LogP3 : Rat := ((7946445237968691865137098888648474918766302637514126192807070929 : Rat) / 44115556958966979661106966439438076790809065922309123712672816430140625)
def q11EdgeS000G001082P00LogP4 : Rat := ((15857346878537446387246383474035200573035334109066881030573235273614530123721570368961 : Rat) / 15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625)
def q11EdgeS000G001082P00LogP5 : Rat := ((31643765544974614691395998686701355536916161625504740927045032282669439989602400532845916057936098818736049 : Rat) / 5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625)
def q11EdgeS000G001082P00LogP6 : Rat := ((63145991920035299885617055560980125152376328122148884537211361185675962968089164361511595208868901156407773017452708220436923041 : Rat) / 1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625)
theorem q11EdgeS000G001082P00LogH6_exact : hsum (q11EdgeS000G001082P00LogY ^ 2) 6 0 = q11EdgeS000G001082P00LogH6 := by
  have hBridge1 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt2 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge6 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge8 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082P00LogH5_exact : hsum (q11EdgeS000G001082P00LogY ^ 2) 5 1 = q11EdgeS000G001082P00LogH5 := by
  have hBridge1 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt2 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge6 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge8 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995527107236565671409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 353343621184183954890225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH6)) = q11EdgeS000G001082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 5 0 q11EdgeS000G001082P00LogH6 q11EdgeS000G001082P00LogH5 q11EdgeS000G001082P00LogH6_exact hBridge32
theorem q11EdgeS000G001082P00LogH4_exact : hsum (q11EdgeS000G001082P00LogY ^ 2) 4 2 = q11EdgeS000G001082P00LogH4 := by
  have hBridge1 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt2 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge6 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge8 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P00LogH4 = N3.frac (433859952999016954981684) (3886779833026023503792475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3886779833026023503792475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995527107236565671409 : Int) * (1 : Int) * (3886779833026023503792475 : Int) = (1995527107236565671409 : Int) * 353343621184183954890225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH5) = N3.frac (1995527107236565671409) (3886779833026023503792475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3886779833026023503792475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3886779833026023503792475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3886779833026023503792475 + (1995527107236565671409 : Int) * 9) * (3886779833026023503792475 : Int) = (433859952999016954981684 : Int) * 9 * 3886779833026023503792475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH5)) = N3.frac (433859952999016954981684) (3886779833026023503792475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3886779833026023503792475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3886779833026023503792475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (433859952999016954981684 : Int) * 3886779833026023503792475 = (433859952999016954981684 : Int) * 3886779833026023503792475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH5)) = q11EdgeS000G001082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 4 1 q11EdgeS000G001082P00LogH5 q11EdgeS000G001082P00LogH4 q11EdgeS000G001082P00LogH5_exact hBridge32
theorem q11EdgeS000G001082P00LogH3_exact : hsum (q11EdgeS000G001082P00LogY ^ 2) 3 3 = q11EdgeS000G001082P00LogH3 := by
  have hBridge1 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt2 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge6 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge8 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P00LogH3 = N3.frac (1379429316025750458039122390910061648229108366167) (9613582026629511094468092038130991702268642398125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P00LogH4 = N3.frac (433859952999016954981684) (3886779833026023503792475) := rfl
  have hInt19 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3886779833026023503792475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1373368860947073013495441719732998814609806056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995527107236565671409 : Int) * (433859952999016954981684 : Int) * (1373368860947073013495441719732998814609806056875 : Int) = (865779296953920649097238739580404802757472756 : Int) * 353343621184183954890225 * 3886779833026023503792475 := rfl
  have hBridge23 : ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH4) = N3.frac (865779296953920649097238739580404802757472756) (1373368860947073013495441719732998814609806056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1373368860947073013495441719732998814609806056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9613582026629511094468092038130991702268642398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1373368860947073013495441719732998814609806056875 + (865779296953920649097238739580404802757472756 : Int) * 7) * (9613582026629511094468092038130991702268642398125 : Int) = (1379429316025750458039122390910061648229108366167 : Int) * 7 * 1373368860947073013495441719732998814609806056875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH4)) = N3.frac (1379429316025750458039122390910061648229108366167) (9613582026629511094468092038130991702268642398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9613582026629511094468092038130991702268642398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9613582026629511094468092038130991702268642398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1379429316025750458039122390910061648229108366167 : Int) * 9613582026629511094468092038130991702268642398125 = (1379429316025750458039122390910061648229108366167 : Int) * 9613582026629511094468092038130991702268642398125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH4)) = q11EdgeS000G001082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 3 2 q11EdgeS000G001082P00LogH4 q11EdgeS000G001082P00LogH3 q11EdgeS000G001082P00LogH4_exact hBridge32
theorem q11EdgeS000G001082P00LogH2_exact : hsum (q11EdgeS000G001082P00LogY ^ 2) 2 4 = q11EdgeS000G001082P00LogH2 := by
  have hBridge1 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt2 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge6 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge8 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P00LogH2 = N3.frac (682132265760737666952388907265537175266536663587034135560530088398984928) (3396897885840457433905236415836731912892298076017802525875806865120828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P00LogH3 = N3.frac (1379429316025750458039122390910061648229108366167) (9613582026629511094468092038130991702268642398125) := rfl
  have hInt19 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9613582026629511094468092038130991702268642398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3396897885840457433905236415836731912892298076017802525875806865120828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995527107236565671409 : Int) * (1379429316025750458039122390910061648229108366167 : Int) * (3396897885840457433905236415836731912892298076017802525875806865120828125 : Int) = (2752688592646180171341624098190792688077048383473630385368715374819303 : Int) * 353343621184183954890225 * 9613582026629511094468092038130991702268642398125 := rfl
  have hBridge23 : ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH3) = N3.frac (2752688592646180171341624098190792688077048383473630385368715374819303) (3396897885840457433905236415836731912892298076017802525875806865120828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3396897885840457433905236415836731912892298076017802525875806865120828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3396897885840457433905236415836731912892298076017802525875806865120828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3396897885840457433905236415836731912892298076017802525875806865120828125 + (2752688592646180171341624098190792688077048383473630385368715374819303 : Int) * 5) * (3396897885840457433905236415836731912892298076017802525875806865120828125 : Int) = (682132265760737666952388907265537175266536663587034135560530088398984928 : Int) * 5 * 3396897885840457433905236415836731912892298076017802525875806865120828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH3)) = N3.frac (682132265760737666952388907265537175266536663587034135560530088398984928) (3396897885840457433905236415836731912892298076017802525875806865120828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3396897885840457433905236415836731912892298076017802525875806865120828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3396897885840457433905236415836731912892298076017802525875806865120828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (682132265760737666952388907265537175266536663587034135560530088398984928 : Int) * 3396897885840457433905236415836731912892298076017802525875806865120828125 = (682132265760737666952388907265537175266536663587034135560530088398984928 : Int) * 3396897885840457433905236415836731912892298076017802525875806865120828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH3)) = q11EdgeS000G001082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 2 3 q11EdgeS000G001082P00LogH3 q11EdgeS000G001082P00LogH2 q11EdgeS000G001082P00LogH3_exact hBridge32
theorem q11EdgeS000G001082P00LogH1_exact : hsum (q11EdgeS000G001082P00LogY ^ 2) 1 5 = q11EdgeS000G001082P00LogH1 := by
  have hBridge1 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt2 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge6 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge8 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P00LogH1 = N3.frac (401451946685634897389753491404686170919346931380379679991597362706073055098773696393731547382927) (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P00LogH2 = N3.frac (682132265760737666952388907265537175266536663587034135560530088398984928) (3396897885840457433905236415836731912892298076017802525875806865120828125) := rfl
  have hInt19 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3396897885840457433905236415836731912892298076017802525875806865120828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995527107236565671409 : Int) * (682132265760737666952388907265537175266536663587034135560530088398984928 : Int) * (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 : Int) = (1361213427046249068158861471188196792844339502311244025596931923275159378030495287366391523552 : Int) * 353343621184183954890225 * 3396897885840457433905236415836731912892298076017802525875806865120828125 := rfl
  have hBridge23 : ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH2) = N3.frac (1361213427046249068158861471188196792844339502311244025596931923275159378030495287366391523552) (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 + (1361213427046249068158861471188196792844339502311244025596931923275159378030495287366391523552 : Int) * 3) * (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 : Int) = (401451946685634897389753491404686170919346931380379679991597362706073055098773696393731547382927 : Int) * 3 * 1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH2)) = N3.frac (401451946685634897389753491404686170919346931380379679991597362706073055098773696393731547382927) (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (401451946685634897389753491404686170919346931380379679991597362706073055098773696393731547382927 : Int) * 1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 = (401451946685634897389753491404686170919346931380379679991597362706073055098773696393731547382927 : Int) * 1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH2)) = q11EdgeS000G001082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 1 4 q11EdgeS000G001082P00LogH2 q11EdgeS000G001082P00LogH1 q11EdgeS000G001082P00LogH2_exact hBridge32
theorem q11EdgeS000G001082P00LogH0_exact : hsum (q11EdgeS000G001082P00LogY ^ 2) 0 6 = q11EdgeS000G001082P00LogH0 := by
  have hBridge1 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt2 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge6 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge8 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P00LogH0 = N3.frac (424909633717339480736386815200015406674446937121576496907434797561138978349337581144203593605884780990412364653564962268) (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P00LogH1 = N3.frac (401451946685634897389753491404686170919346931380379679991597362706073055098773696393731547382927) (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125) := rfl
  have hInt19 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995527107236565671409 : Int) * (401451946685634897389753491404686170919346931380379679991597362706073055098773696393731547382927 : Int) * (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 : Int) = (801108241864072994552553927902390617148743406859289216985021439676232448558863343013524697983617563027735622578634143 : Int) * 353343621184183954890225 * 1200272199775765944964783889800493922379507775634205307898001292348393687162229603319095467578125 := rfl
  have hBridge23 : ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH1) = N3.frac (801108241864072994552553927902390617148743406859289216985021439676232448558863343013524697983617563027735622578634143) (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 + (801108241864072994552553927902390617148743406859289216985021439676232448558863343013524697983617563027735622578634143 : Int) * 1) * (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 : Int) = (424909633717339480736386815200015406674446937121576496907434797561138978349337581144203593605884780990412364653564962268 : Int) * 1 * 424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH1)) = N3.frac (424909633717339480736386815200015406674446937121576496907434797561138978349337581144203593605884780990412364653564962268) (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (424909633717339480736386815200015406674446937121576496907434797561138978349337581144203593605884780990412364653564962268 : Int) * 424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 = (424909633717339480736386815200015406674446937121576496907434797561138978349337581144203593605884780990412364653564962268 : Int) * 424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P00LogY ^ 2) * q11EdgeS000G001082P00LogH1)) = q11EdgeS000G001082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 0 5 q11EdgeS000G001082P00LogH1 q11EdgeS000G001082P00LogH0 q11EdgeS000G001082P00LogH1_exact hBridge32
theorem q11EdgeS000G001082P00LogP0_exact : (q11EdgeS000G001082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P00LogP0 := by
  have hBridge1 : q11EdgeS000G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082P00LogP1_exact : (q11EdgeS000G001082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P00LogP1 := by
  have hBridge1 : q11EdgeS000G001082P00LogP1 = N3.frac (1995527107236565671409) (353343621184183954890225) := rfl
  have hBridge2 : q11EdgeS000G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt4 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge8 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge10 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1995527107236565671409 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 1 * 353343621184183954890225 := rfl
  have hBridge15 : (q11EdgeS000G001082P00LogP0 * (q11EdgeS000G001082P00LogY ^ 2)) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1995527107236565671409 : Int) * 353343621184183954890225 = (1995527107236565671409 : Int) * 353343621184183954890225 := rfl
  have hBridge19 : (q11EdgeS000G001082P00LogP0 * (q11EdgeS000G001082P00LogY ^ 2)) = q11EdgeS000G001082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 0 q11EdgeS000G001082P00LogP0 q11EdgeS000G001082P00LogP1 q11EdgeS000G001082P00LogP0_exact hBridge19
theorem q11EdgeS000G001082P00LogP2_exact : (q11EdgeS000G001082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P00LogP2 := by
  have hBridge1 : q11EdgeS000G001082P00LogP2 = N3.frac (3982128435715935868820592084415190960045281) (124851714631552092135949247248454437691800550625) := rfl
  have hBridge2 : q11EdgeS000G001082P00LogP1 = N3.frac (1995527107236565671409) (353343621184183954890225) := rfl
  have hBridge3 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt4 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge8 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge10 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge9.trans hBridge8
  have hInt11 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124851714631552092135949247248454437691800550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1995527107236565671409 : Int) * (1995527107236565671409 : Int) * (124851714631552092135949247248454437691800550625 : Int) = (3982128435715935868820592084415190960045281 : Int) * 353343621184183954890225 * 353343621184183954890225 := rfl
  have hBridge15 : (q11EdgeS000G001082P00LogP1 * (q11EdgeS000G001082P00LogY ^ 2)) = N3.frac (3982128435715935868820592084415190960045281) (124851714631552092135949247248454437691800550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124851714631552092135949247248454437691800550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124851714631552092135949247248454437691800550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3982128435715935868820592084415190960045281 : Int) * 124851714631552092135949247248454437691800550625 = (3982128435715935868820592084415190960045281 : Int) * 124851714631552092135949247248454437691800550625 := rfl
  have hBridge19 : (q11EdgeS000G001082P00LogP1 * (q11EdgeS000G001082P00LogY ^ 2)) = q11EdgeS000G001082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 1 q11EdgeS000G001082P00LogP1 q11EdgeS000G001082P00LogP2 q11EdgeS000G001082P00LogP1_exact hBridge19
theorem q11EdgeS000G001082P00LogP3_exact : (q11EdgeS000G001082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P00LogP3 := by
  have hBridge1 : q11EdgeS000G001082P00LogP3 = N3.frac (7946445237968691865137098888648474918766302637514126192807070929) (44115556958966979661106966439438076790809065922309123712672816430140625) := rfl
  have hBridge2 : q11EdgeS000G001082P00LogP2 = N3.frac (3982128435715935868820592084415190960045281) (124851714631552092135949247248454437691800550625) := rfl
  have hBridge3 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt4 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge8 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge10 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge9.trans hBridge8
  have hInt11 : (124851714631552092135949247248454437691800550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44115556958966979661106966439438076790809065922309123712672816430140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3982128435715935868820592084415190960045281 : Int) * (1995527107236565671409 : Int) * (44115556958966979661106966439438076790809065922309123712672816430140625 : Int) = (7946445237968691865137098888648474918766302637514126192807070929 : Int) * 124851714631552092135949247248454437691800550625 * 353343621184183954890225 := rfl
  have hBridge15 : (q11EdgeS000G001082P00LogP2 * (q11EdgeS000G001082P00LogY ^ 2)) = N3.frac (7946445237968691865137098888648474918766302637514126192807070929) (44115556958966979661106966439438076790809065922309123712672816430140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44115556958966979661106966439438076790809065922309123712672816430140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44115556958966979661106966439438076790809065922309123712672816430140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7946445237968691865137098888648474918766302637514126192807070929 : Int) * 44115556958966979661106966439438076790809065922309123712672816430140625 = (7946445237968691865137098888648474918766302637514126192807070929 : Int) * 44115556958966979661106966439438076790809065922309123712672816430140625 := rfl
  have hBridge19 : (q11EdgeS000G001082P00LogP2 * (q11EdgeS000G001082P00LogY ^ 2)) = q11EdgeS000G001082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 2 q11EdgeS000G001082P00LogP2 q11EdgeS000G001082P00LogP3 q11EdgeS000G001082P00LogP2_exact hBridge19
theorem q11EdgeS000G001082P00LogP4_exact : (q11EdgeS000G001082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P00LogP4 := by
  have hBridge1 : q11EdgeS000G001082P00LogP4 = N3.frac (15857346878537446387246383474035200573035334109066881030573235273614530123721570368961) (15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625) := rfl
  have hBridge2 : q11EdgeS000G001082P00LogP3 = N3.frac (7946445237968691865137098888648474918766302637514126192807070929) (44115556958966979661106966439438076790809065922309123712672816430140625) := rfl
  have hBridge3 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt4 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge8 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge10 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge9.trans hBridge8
  have hInt11 : (44115556958966979661106966439438076790809065922309123712672816430140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7946445237968691865137098888648474918766302637514126192807070929 : Int) * (1995527107236565671409 : Int) * (15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625 : Int) = (15857346878537446387246383474035200573035334109066881030573235273614530123721570368961 : Int) * 44115556958966979661106966439438076790809065922309123712672816430140625 * 353343621184183954890225 := rfl
  have hBridge15 : (q11EdgeS000G001082P00LogP3 * (q11EdgeS000G001082P00LogY ^ 2)) = N3.frac (15857346878537446387246383474035200573035334109066881030573235273614530123721570368961) (15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15857346878537446387246383474035200573035334109066881030573235273614530123721570368961 : Int) * 15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625 = (15857346878537446387246383474035200573035334109066881030573235273614530123721570368961 : Int) * 15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625 := rfl
  have hBridge19 : (q11EdgeS000G001082P00LogP3 * (q11EdgeS000G001082P00LogY ^ 2)) = q11EdgeS000G001082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 3 q11EdgeS000G001082P00LogP3 q11EdgeS000G001082P00LogP4 q11EdgeS000G001082P00LogP3_exact hBridge19
theorem q11EdgeS000G001082P00LogP5_exact : (q11EdgeS000G001082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P00LogP5 := by
  have hBridge1 : q11EdgeS000G001082P00LogP5 = N3.frac (31643765544974614691395998686701355536916161625504740927045032282669439989602400532845916057936098818736049) (5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625) := rfl
  have hBridge2 : q11EdgeS000G001082P00LogP4 = N3.frac (15857346878537446387246383474035200573035334109066881030573235273614530123721570368961) (15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625) := rfl
  have hBridge3 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt4 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge8 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge10 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge9.trans hBridge8
  have hInt11 : (15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15857346878537446387246383474035200573035334109066881030573235273614530123721570368961 : Int) * (1995527107236565671409 : Int) * (5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625 : Int) = (31643765544974614691395998686701355536916161625504740927045032282669439989602400532845916057936098818736049 : Int) * 15587950646438518765776414153253167823110490592652016985688328472057060872236748095053187890625 * 353343621184183954890225 := rfl
  have hBridge15 : (q11EdgeS000G001082P00LogP4 * (q11EdgeS000G001082P00LogY ^ 2)) = N3.frac (31643765544974614691395998686701355536916161625504740927045032282669439989602400532845916057936098818736049) (5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31643765544974614691395998686701355536916161625504740927045032282669439989602400532845916057936098818736049 : Int) * 5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625 = (31643765544974614691395998686701355536916161625504740927045032282669439989602400532845916057936098818736049 : Int) * 5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625 := rfl
  have hBridge19 : (q11EdgeS000G001082P00LogP4 * (q11EdgeS000G001082P00LogY ^ 2)) = q11EdgeS000G001082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 4 q11EdgeS000G001082P00LogP4 q11EdgeS000G001082P00LogP5 q11EdgeS000G001082P00LogP4_exact hBridge19
theorem q11EdgeS000G001082P00LogP6_exact : (q11EdgeS000G001082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P00LogP6 := by
  have hBridge1 : q11EdgeS000G001082P00LogP6 = N3.frac (63145991920035299885617055560980125152376328122148884537211361185675962968089164361511595208868901156407773017452708220436923041) (1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625) := rfl
  have hBridge2 : q11EdgeS000G001082P00LogP5 = N3.frac (31643765544974614691395998686701355536916161625504740927045032282669439989602400532845916057936098818736049) (5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625) := rfl
  have hBridge3 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hInt4 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge8 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge10 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge9.trans hBridge8
  have hInt11 : (5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31643765544974614691395998686701355536916161625504740927045032282669439989602400532845916057936098818736049 : Int) * (1995527107236565671409 : Int) * (1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625 : Int) = (63145991920035299885617055560980125152376328122148884537211361185675962968089164361511595208868901156407773017452708220436923041 : Int) * 5507902928252927373270574821715753455289586931359963736239607482096918777932191140275195700102612512043956221181640625 * 353343621184183954890225 := rfl
  have hBridge15 : (q11EdgeS000G001082P00LogP5 * (q11EdgeS000G001082P00LogY ^ 2)) = N3.frac (63145991920035299885617055560980125152376328122148884537211361185675962968089164361511595208868901156407773017452708220436923041) (1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63145991920035299885617055560980125152376328122148884537211361185675962968089164361511595208868901156407773017452708220436923041 : Int) * 1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625 = (63145991920035299885617055560980125152376328122148884537211361185675962968089164361511595208868901156407773017452708220436923041 : Int) * 1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625 := rfl
  have hBridge19 : (q11EdgeS000G001082P00LogP5 * (q11EdgeS000G001082P00LogY ^ 2)) = q11EdgeS000G001082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00LogY ^ 2) 5 q11EdgeS000G001082P00LogP5 q11EdgeS000G001082P00LogP6 q11EdgeS000G001082P00LogP5_exact hBridge19
def q11EdgeS000G001082P00LogPositive : QI := ⟨((6600843683 : Rat) / 4294967296), ((1689815982849 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P00LogPositive_exact : logPos q11EdgeS000G001082P00LogArgument q11EdgeS000G001082P00LogK = q11EdgeS000G001082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082P00LogArgument q11EdgeS000G001082P00LogK q11EdgeS000G001082P00LogDown q11EdgeS000G001082P00LogUp q11EdgeS000G001082P00LogY q11EdgeS000G001082P00LogH0 q11EdgeS000G001082P00LogP6 q11EdgeS000G001082P00LogPositive
    q11EdgeS000G001082P00LogDown_exact q11EdgeS000G001082P00LogUp_exact q11EdgeS000G001082P00LogY_exact q11EdgeS000G001082P00LogH0_exact q11EdgeS000G001082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P00LogDown = N3.frac (319549230041) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G001082P00LogUp = N3.frac (1278196920165) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P00LogY = N3.frac (44671323097) (594427136985) := rfl
  have hBridge7 : q11EdgeS000G001082P00LogH0 = N3.frac (424909633717339480736386815200015406674446937121576496907434797561138978349337581144203593605884780990412364653564962268) (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125) := rfl
  have hBridge8 : q11EdgeS000G001082P00LogP6 = N3.frac (63145991920035299885617055560980125152376328122148884537211361185675962968089164361511595208868901156407773017452708220436923041) (1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319549230041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319549230040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594427136985 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594427136984 rfl
  have hInt15 : (0 : Int) * 594427136985 ≤ (44671323097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44671323097 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G001082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44671323097 : Int) * (424909633717339480736386815200015406674446937121576496907434797561138978349337581144203593605884780990412364653564962268 : Int) * (252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 : Int) = (18981275534815197115209342906170718910932069421939986863353441143314426913163746823217173678716962332177794400703182902352441903996 : Int) * 594427136985 * 424108525475475407741834261272113016057298193714717207690449776121462745900778717801190068907901163427384629030986328125 := rfl
  have hBridge21 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0) = N3.frac (18981275534815197115209342906170718910932069421939986863353441143314426913163746823217173678716962332177794400703182902352441903996) (252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18981275534815197115209342906170718910932069421939986863353441143314426913163746823217173678716962332177794400703182902352441903996 : Int) * (252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 : Int) = (37962551069630394230418685812341437821864138843879973726706882286628853826327493646434347357433924664355588801406365804704883807992 : Int) * 1 * 252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) = N3.frac (37962551069630394230418685812341437821864138843879973726706882286628853826327493646434347357433924664355588801406365804704883807992) (252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1156863611753104703674561660428054283362545324001194730112685468197932256636714190899698666091372924890518180372081757341840598894681972091955416259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44671323097 : Int) * (63145991920035299885617055560980125152376328122148884537211361185675962968089164361511595208868901156407773017452708220436923041 : Int) * (1156863611753104703674561660428054283362545324001194730112685468197932256636714190899698666091372924890518180372081757341840598894681972091955416259765625 : Int) = (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977 : Int) * 594427136985 * 1946182365799859906398518880244244412021534256067312996771369075549965668491954592455085012342226226585701072679774499312667174520957275390625 := rfl
  have hBridge31 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) = N3.frac (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977) (1156863611753104703674561660428054283362545324001194730112685468197932256636714190899698666091372924890518180372081757341840598894681972091955416259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594427136985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44671323097 : Int) * (44671323097 : Int) * (353343621184183954890225 : Int) = (1995527107236565671409 : Int) * 594427136985 * 594427136985 := rfl
  have hBridge36 : (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) = N3.frac (1995527107236565671409) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G001082P00LogY ^ 2) = (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogY) := pow_two q11EdgeS000G001082P00LogY
  have hBridge38 : (q11EdgeS000G001082P00LogY ^ 2) = N3.frac (1995527107236565671409) (353343621184183954890225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 353343621184183954890225 - (1995527107236565671409 : Int) * 1) * (353343621184183954890225 : Int) = (351348094076947389218816 : Int) * 1 * 353343621184183954890225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2)) = N3.frac (351348094076947389218816) (353343621184183954890225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1156863611753104703674561660428054283362545324001194730112685468197932256636714190899698666091372924890518180372081757341840598894681972091955416259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (353343621184183954890225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1150330162277231579362256544497691637826216402153883262548119687419640257308468400423826355043206049539365587420436666182017054459314713500057600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351348094076947389218816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977 : Int) * 353343621184183954890225 * (1150330162277231579362256544497691637826216402153883262548119687419640257308468400423826355043206049539365587420436666182017054459314713500057600000000000 : Int) = (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977 : Int) * 1156863611753104703674561660428054283362545324001194730112685468197932256636714190899698666091372924890518180372081757341840598894681972091955416259765625 * (351348094076947389218816 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))) = N3.frac (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977) (1150330162277231579362256544497691637826216402153883262548119687419640257308468400423826355043206049539365587420436666182017054459314713500057600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1150330162277231579362256544497691637826216402153883262548119687419640257308468400423826355043206049539365587420436666182017054459314713500057600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (575165081138615789681128272248845818913108201076941631274059843709820128654234200211913177521603024769682793710218333091008527229657356750028800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977 : Int) * (575165081138615789681128272248845818913108201076941631274059843709820128654234200211913177521603024769682793710218333091008527229657356750028800000000000 : Int) = (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977 : Int) * 1 * 1150330162277231579362256544497691637826216402153883262548119687419640257308468400423826355043206049539365587420436666182017054459314713500057600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2)))) = N3.frac (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977) (575165081138615789681128272248845818913108201076941631274059843709820128654234200211913177521603024769682793710218333091008527229657356750028800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G001082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G001082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G001082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G001082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278196920165 : Int) * 274877906944 - (319549230041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G001082P00LogUp - q11EdgeS000G001082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278196920164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319549230041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1278196920164 : Int) = (1 : Int) * 1099511627776 * (319549230041 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G001082P00LogUp - q11EdgeS000G001082P00LogDown) / q11EdgeS000G001082P00LogDown) = N3.frac (1) (1278196920164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (575165081138615789681128272248845818913108201076941631274059843709820128654234200211913177521603024769682793710218333091008527229657356750028800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14762570415891138601815625654387042685436443827641501869367535988552049968792011138772438223054477635755191705228937216002552198894538823250739200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((37962551069630394230418685812341437821864138843879973726706882286628853826327493646434347357433924664355588801406365804704883807992 : Int) * 575165081138615789681128272248845818913108201076941631274059843709820128654234200211913177521603024769682793710218333091008527229657356750028800000000000 - (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977 : Int) * 252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125) * (14762570415891138601815625654387042685436443827641501869367535988552049968792011138772438223054477635755191705228937216002552198894538823250739200000000000 : Int) = (2223011660768830847451516876506871959030739002736943447458955105832444430247488281420840453306717155992806269984823641642172657415398496611293990143628169 : Int) * 252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 * 575165081138615789681128272248845818913108201076941631274059843709820128654234200211913177521603024769682793710218333091008527229657356750028800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))))) = N3.frac (2223011660768830847451516876506871959030739002736943447458955105832444430247488281420840453306717155992806269984823641642172657415398496611293990143628169) (14762570415891138601815625654387042685436443827641501869367535988552049968792011138772438223054477635755191705228937216002552198894538823250739200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G001082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14762570415891138601815625654387042685436443827641501869367535988552049968792011138772438223054477635755191705228937216002552198894538823250739200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (144165726717686900408355719281123463724965271754311541693042343638203612976484483777074592022016383161671793996376340000024923817329480695808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2223011660768830847451516876506871959030739002736943447458955105832444430247488281420840453306717155992806269984823641642172657415398496611293990143628169 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14762570415891138601815625654387042685436443827641501869367535988552049968792011138772438223054477635755191705228937216002552198894538823250739200000000000) * (144165726717686900408355719281123463724965271754311541693042343638203612976484483777074592022016383161671793996376340000024923817329480695808000000000000000000000 : Int) = (221565232265176120935152660521670947470634049408181268246155743916468296629212407376250240498152816092830831609990006803493659461149679803009991625076646867538497 : Int) * 14762570415891138601815625654387042685436443827641501869367535988552049968792011138772438223054477635755191705228937216002552198894538823250739200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))))) + ((q11EdgeS000G001082P00LogK : Rat) * L2.lo)) = N3.frac (221565232265176120935152660521670947470634049408181268246155743916468296629212407376250240498152816092830831609990006803493659461149679803009991625076646867538497) (144165726717686900408355719281123463724965271754311541693042343638203612976484483777074592022016383161671793996376340000024923817329480695808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (575165081138615789681128272248845818913108201076941631274059843709820128654234200211913177521603024769682793710218333091008527229657356750028800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((37962551069630394230418685812341437821864138843879973726706882286628853826327493646434347357433924664355588801406365804704883807992 : Int) * 575165081138615789681128272248845818913108201076941631274059843709820128654234200211913177521603024769682793710218333091008527229657356750028800000000000 + (2820815007340448268835686632178343756677299310879000103099916034904495950094118161897822180887259883473248560344868548832805687673034777977 : Int) * 252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125) * (8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000 : Int) = (1333806996461385389573136211710803314566714494629871729294148136702642135562368027327767170823416746518855089595305161040962216400543148381956723557338593 : Int) * 252101616569316782455754043940364604156293098004251271626347684546815317656136438104580667086738554221490834981285517878021533203125 * 575165081138615789681128272248845818913108201076941631274059843709820128654234200211913177521603024769682793710218333091008527229657356750028800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))))) = N3.frac (1333806996461385389573136211710803314566714494629871729294148136702642135562368027327767170823416746518855089595305161040962216400543148381956723557338593) (8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278196920164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1333806996461385389573136211710803314566714494629871729294148136702642135562368027327767170823416746518855089595305161040962216400543148381956723557338593 : Int) * 1278196920164 + (1 : Int) * 8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000) * (8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000 : Int) = (1333806996468315106043113474416156339755473617504542222276668342018492222199512964097590898025804600553616085983680366651255682457020113516620403557338593 : Int) * 8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000 * 1278196920164 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))))) + ((q11EdgeS000G001082P00LogUp - q11EdgeS000G001082P00LogDown) / q11EdgeS000G001082P00LogDown)) = N3.frac (1333806996468315106043113474416156339755473617504542222276668342018492222199512964097590898025804600553616085983680366651255682457020113516620403557338593) (8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G001082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (432497180153060701225067157843370391174895815262934625079127030914610838929453451331223776066049149485015381989129020000074771451988442087424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1333806996468315106043113474416156339755473617504542222276668342018492222199512964097590898025804600553616085983680366651255682457020113516620403557338593 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000) * (432497180153060701225067157843370391174895815262934625079127030914610838929453451331223776066049149485015381989129020000074771451988442087424000000000000000000000 : Int) = (664695696795870970109653217551883083166746336049135631155645894401367554257474186895906438584513366263085231639562381486108825944682229848924851443092984459446589 : Int) * 8857542249534683161089375392632225611261866296584901121620521593131229981275206683263462933832686581453115023137362329601531319336723293950443520000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))))) + ((q11EdgeS000G001082P00LogUp - q11EdgeS000G001082P00LogDown) / q11EdgeS000G001082P00LogDown)) + ((q11EdgeS000G001082P00LogK : Rat) * L2.hi)) = N3.frac (664695696795870970109653217551883083166746336049135631155645894401367554257474186895906438584513366263085231639562381486108825944682229848924851443092984459446589) (432497180153060701225067157843370391174895815262934625079127030914610838929453451331223776066049149485015381989129020000074771451988442087424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (144165726717686900408355719281123463724965271754311541693042343638203612976484483777074592022016383161671793996376340000024923817329480695808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689815982848 : Int) * 144165726717686900408355719281123463724965271754311541693042343638203612976484483777074592022016383161671793996376340000024923817329480695808000000000000000000000 ≤ (221565232265176120935152660521670947470634049408181268246155743916468296629212407376250240498152816092830831609990006803493659461149679803009991625076646867538497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7049770054820780605926908848767779420424693384324809735867816880613281537318165343245776328215732513796435967495092946767035956468482578967498091184290814492672 rfl
  have hInt114 : (221565232265176120935152660521670947470634049408181268246155743916468296629212407376250240498152816092830831609990006803493659461149679803009991625076646867538497 : Int) * 1099511627776 < ((1689815982848 : Int)+1) * 144165726717686900408355719281123463724965271754311541693042343638203612976484483777074592022016383161671793996376340000024923817329480695808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137115956662866119802428810432355684304540578369986731957174526757590331439166318433828815693800650647875358028881247053257887860860998116840501908815709185507327 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))))) + ((q11EdgeS000G001082P00LogK : Rat) * L2.lo))) = N3.frac (1689815982848) 1099511627776 := root129_rdn_cert (1689815982848 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (432497180153060701225067157843370391174895815262934625079127030914610838929453451331223776066049149485015381989129020000074771451988442087424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689815982849 : Int)-1) * 432497180153060701225067157843370391174895815262934625079127030914610838929453451331223776066049149485015381989129020000074771451988442087424000000000000000000000 < (664695696795870970109653217551883083166746336049135631155645894401367554257474186895906438584513366263085231639562381486108825944682229848924851443092984459446589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397850024888113455445932902598051250530913506889923851081849513099238251482497815380562183458384535483039205181202192086998162356022673190597975131990531520856063 rfl
  have hInt118 : (664695696795870970109653217551883083166746336049135631155645894401367554257474186895906438584513366263085231639562381486108825944682229848924851443092984459446589 : Int) * 1099511627776 ≤ (1689815982849 : Int) * 432497180153060701225067157843370391174895815262934625079127030914610838929453451331223776066049149485015381989129020000074771451988442087424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34647155264947245779134255245319140643982308373010773997277517815372587446955635950661592607664614001976176807926827913076609095965768896826024868009468479143936 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))))) + ((q11EdgeS000G001082P00LogUp - q11EdgeS000G001082P00LogDown) / q11EdgeS000G001082P00LogDown)) + ((q11EdgeS000G001082P00LogK : Rat) * L2.hi))) = N3.frac (1689815982849) 1099511627776 := root129_rup_cert (1689815982849 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G001082P00LogPositive.lo = N3.frac (6600843683) (4294967296) := rfl
  have hBridge121 : q11EdgeS000G001082P00LogPositive.hi = N3.frac (1689815982849) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689815982848 : Int) * 4294967296 = (6600843683 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))))) + ((q11EdgeS000G001082P00LogK : Rat) * L2.lo))) = q11EdgeS000G001082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689815982849 : Int) * 1099511627776 = (1689815982849 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P00LogY * q11EdgeS000G001082P00LogP6) / ((1 : Rat) - (q11EdgeS000G001082P00LogY ^ 2))))) + ((q11EdgeS000G001082P00LogUp - q11EdgeS000G001082P00LogDown) / q11EdgeS000G001082P00LogDown)) + ((q11EdgeS000G001082P00LogK : Rat) * L2.hi))) = q11EdgeS000G001082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G001082P00LogValue : QI := ⟨((6600843683 : Rat) / 4294967296), ((1689815982849 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P00LogValue_exact : logI q11EdgeS000G001082P00LogArgument = q11EdgeS000G001082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082P00LogArgument q11EdgeS000G001082P00LogK q11EdgeS000G001082P00LogPositive q11EdgeS000G001082P00LogValue q11EdgeS000G001082P00LogK_exact q11EdgeS000G001082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P00LogArgument = N3.frac (7265727526006215053806576068839388864488401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (7265727526006215053806576068839388864488401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7265727526006215053806576068839388864488400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P00LogPositive.lo = N3.frac (6600843683) (4294967296) := rfl
  have hBridge10 : q11EdgeS000G001082P00LogPositive.hi = N3.frac (1689815982849) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G001082P00LogValue.lo = N3.frac (6600843683) (4294967296) := rfl
  have hBridge12 : q11EdgeS000G001082P00LogValue.hi = N3.frac (1689815982849) (1099511627776) := rfl
  have hInt13 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6600843683 : Int) * 4294967296 = (6600843683 : Int) * 4294967296 := rfl
  have hBridge16 : q11EdgeS000G001082P00LogPositive.lo = q11EdgeS000G001082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689815982849 : Int) * 1099511627776 = (1689815982849 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G001082P00LogPositive.hi = q11EdgeS000G001082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082P00AtanMagnitude : Rat := ((2695499337860077392951 : Rat) / 3293266175000000000)
def q11EdgeS000G001082P00AtanReduced : Rat := ((3293266175000000000 : Rat) / 2695499337860077392951)
def q11EdgeS000G001082P00AtanRatio : Rat := ((3293266175000000000 : Rat) / 2695499337860077392951)
def q11EdgeS000G001082P00AtanDown : Rat := ((1343344589 : Rat) / 1099511627776)
def q11EdgeS000G001082P00AtanUp : Rat := ((671672295 : Rat) / 549755813888)
def q11EdgeS000G001082P00AtanIndex : Nat := 0
theorem q11EdgeS000G001082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082P00AtanArgument = q11EdgeS000G001082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082P00AtanArgument = N3.frac (2695499337860077392951) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (2695499337860077392951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695499337860077392951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082P00AtanMagnitude = N3.frac (2695499337860077392951) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695499337860077392951 : Int) * 3293266175000000000 = (2695499337860077392951 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082P00AtanArgument = q11EdgeS000G001082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082P00AtanMagnitude = q11EdgeS000G001082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G001082P00AtanMagnitude = N3.frac (2695499337860077392951) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (2695499337860077392951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2692206071685077392950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (2695499337860077392951 : Int) = (3293266175000000000 : Int) * 1 * (2695499337860077392951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082P00AtanMagnitude) = N3.frac (3293266175000000000) (2695499337860077392951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082P00AtanReduced = N3.frac (3293266175000000000) (2695499337860077392951) := rfl
  have hInt14 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 2695499337860077392951 = (3293266175000000000 : Int) * 2695499337860077392951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082P00AtanMagnitude) = q11EdgeS000G001082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082P00AtanIndex_exact : atIdx q11EdgeS000G001082P00AtanReduced = q11EdgeS000G001082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G001082P00AtanReduced = N3.frac (3293266175000000000) (2695499337860077392951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2695499337860077392951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695499337860077392950 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 2695499337860077392951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2669153208460077392950 rfl
  have hBridge13 : q11EdgeS000G001082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082P00AtanIndex]
theorem q11EdgeS000G001082P00AtanRatio_exact : (q11EdgeS000G001082P00AtanReduced - (q11EdgeS000G001082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082P00AtanReduced * ((q11EdgeS000G001082P00AtanIndex : Rat) / 4)) = q11EdgeS000G001082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G001082P00AtanReduced = N3.frac (3293266175000000000) (2695499337860077392951) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 2695499337860077392951) * (2695499337860077392951 : Int) = (3293266175000000000 : Int) * 2695499337860077392951 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082P00AtanReduced - ((q11EdgeS000G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (2695499337860077392951) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2695499337860077392951 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082P00AtanReduced * ((q11EdgeS000G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082P00AtanReduced * ((q11EdgeS000G001082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (2695499337860077392951 : Int) = (3293266175000000000 : Int) * 2695499337860077392951 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P00AtanReduced - ((q11EdgeS000G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P00AtanReduced * ((q11EdgeS000G001082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (2695499337860077392951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082P00AtanRatio = N3.frac (3293266175000000000) (2695499337860077392951) := rfl
  have hInt35 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2695499337860077392951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 2695499337860077392951 = (3293266175000000000 : Int) * 2695499337860077392951 := rfl
  have hBridge38 : ((q11EdgeS000G001082P00AtanReduced - ((q11EdgeS000G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P00AtanReduced * ((q11EdgeS000G001082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082P00AtanDown_exact : rdn q11EdgeS000G001082P00AtanRatio = q11EdgeS000G001082P00AtanDown := by
  have hBridge1 : q11EdgeS000G001082P00AtanRatio = N3.frac (3293266175000000000) (2695499337860077392951) := rfl
  have hInt2 : 0 < (2695499337860077392951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1343344589 : Int) * 2695499337860077392951 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2606473471858047407861 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((1343344589 : Int)+1) * 2695499337860077392951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89025866002029985089 rfl
  have hBridge5 : (rdn q11EdgeS000G001082P00AtanRatio) = N3.frac (1343344589) 1099511627776 := root129_rdn_cert (1343344589 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1343344589 : Int) * 1099511627776 = (1343344589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082P00AtanRatio) = q11EdgeS000G001082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082P00AtanUp_exact : rup q11EdgeS000G001082P00AtanRatio = q11EdgeS000G001082P00AtanUp := by
  have hBridge1 : q11EdgeS000G001082P00AtanRatio = N3.frac (3293266175000000000) (2695499337860077392951) := rfl
  have hInt2 : 0 < (2695499337860077392951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1343344590 : Int)-1) * 2695499337860077392951 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2606473471858047407860 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (1343344590 : Int) * 2695499337860077392951 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89025866002029985090 rfl
  have hBridge5 : (rup q11EdgeS000G001082P00AtanRatio) = N3.frac (1343344590) 1099511627776 := root129_rup_cert (1343344590 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P00AtanUp = N3.frac (671672295) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1343344590 : Int) * 549755813888 = (671672295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082P00AtanRatio) = q11EdgeS000G001082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082P00AtanH0 : Rat := ((8947491375572033040518741857672314452609548427583908879651612448013076177821864918537525722934544883145931482401621979356973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G001082P00AtanH1 : Rat := ((2467062816924619920105899295281804648806439100617514738836327074511627472369997521811683129833360027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G001082P00AtanH2 : Rat := ((1224423710385452052822918571854168338292007316711162696344991477059481833693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G001082P00AtanH3 : Rat := ((144688494113000947591535640140778908593244764842415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G001082P00AtanH4 : Rat := ((13298167774588757761557647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G001082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P00AtanP1 : Rat := ((1804574684795578921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G001082P00AtanP2 : Rat := ((3256489793005063016554217747539524241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G001082P00AtanP3 : Rat := ((5876579041752131639264895642880538428299459944508123961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G001082P00AtanP4 : Rat := ((10604725771946158172461225886060451392738854681416925539888896460626626081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G001082P00AtanP5 : Rat := ((19137019667253290736229050794532193081718321441047994320614011097706162908132783565392438601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G001082P00AtanP6 : Rat := ((34534181233960401736319818766791285098236940963206735977955952193423815061391333594060955298070426327742329521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G001082P00AtanH6_exact : hsum (-q11EdgeS000G001082P00AtanDown ^ 2) 6 0 = q11EdgeS000G001082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge8 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (-1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082P00AtanH5_exact : hsum (-q11EdgeS000G001082P00AtanDown ^ 2) 5 1 = q11EdgeS000G001082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge8 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (-1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1804574684795578921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH6)) = q11EdgeS000G001082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P00AtanDown ^ 2) 5 0 q11EdgeS000G001082P00AtanH6 q11EdgeS000G001082P00AtanH5 q11EdgeS000G001082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9d632df3e1ab68a9 : q11EdgeS000G001082P00AtanH4 = N3.frac (13298167774588757761557647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanH4_exact : hsum (-q11EdgeS000G001082P00AtanDown ^ 2) 4 2 = q11EdgeS000G001082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge8 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (-1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P00AtanH4 = N3.frac (13298167774588757761557647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d632df3e1ab68a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1804574684795578921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1804574684795578921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH5) = N3.frac (-1804574684795578921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1804574684795578921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298167774588757761557647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH5)) = N3.frac (13298167774588757761557647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298167774588757761557647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298167774588757761557647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH5)) = q11EdgeS000G001082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P00AtanDown ^ 2) 4 1 q11EdgeS000G001082P00AtanH5 q11EdgeS000G001082P00AtanH4 q11EdgeS000G001082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9264929666a72707 : q11EdgeS000G001082P00AtanH3 = N3.frac (144688494113000947591535640140778908593244764842415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanH3_exact : hsum (-q11EdgeS000G001082P00AtanDown ^ 2) 3 3 = q11EdgeS000G001082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge8 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (-1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P00AtanH3 = N3.frac (144688494113000947591535640140778908593244764842415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9264929666a72707
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P00AtanH4 = N3.frac (13298167774588757761557647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d632df3e1ab68a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1804574684795578921 : Int) * (13298167774588757761557647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23997536920187232736899733301478956079558887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH4) = N3.frac (-23997536920187232736899733301478956079558887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23997536920187232736899733301478956079558887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688494113000947591535640140778908593244764842415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH4)) = N3.frac (144688494113000947591535640140778908593244764842415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688494113000947591535640140778908593244764842415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688494113000947591535640140778908593244764842415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH4)) = q11EdgeS000G001082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P00AtanDown ^ 2) 3 2 q11EdgeS000G001082P00AtanH4 q11EdgeS000G001082P00AtanH3 q11EdgeS000G001082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_993e5fb61b8de672 : q11EdgeS000G001082P00AtanH2 = N3.frac (1224423710385452052822918571854168338292007316711162696344991477059481833693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanH2_exact : hsum (-q11EdgeS000G001082P00AtanDown ^ 2) 2 4 = q11EdgeS000G001082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge8 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (-1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P00AtanH2 = N3.frac (1224423710385452052822918571854168338292007316711162696344991477059481833693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_993e5fb61b8de672
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P00AtanH3 = N3.frac (144688494113000947591535640140778908593244764842415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9264929666a72707
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1804574684795578921 : Int) * (144688494113000947591535640140778908593244764842415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-261101193657515661319232134838635287804764728248326656324087260734215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH3) = N3.frac (-261101193657515661319232134838635287804764728248326656324087260734215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-261101193657515661319232134838635287804764728248326656324087260734215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224423710385452052822918571854168338292007316711162696344991477059481833693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH3)) = N3.frac (1224423710385452052822918571854168338292007316711162696344991477059481833693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224423710385452052822918571854168338292007316711162696344991477059481833693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224423710385452052822918571854168338292007316711162696344991477059481833693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH3)) = q11EdgeS000G001082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P00AtanDown ^ 2) 2 3 q11EdgeS000G001082P00AtanH3 q11EdgeS000G001082P00AtanH2 q11EdgeS000G001082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd0a06f2e73e271a : q11EdgeS000G001082P00AtanH1 = N3.frac (2467062816924619920105899295281804648806439100617514738836327074511627472369997521811683129833360027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanH1_exact : hsum (-q11EdgeS000G001082P00AtanDown ^ 2) 1 5 = q11EdgeS000G001082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge8 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (-1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P00AtanH1 = N3.frac (2467062816924619920105899295281804648806439100617514738836327074511627472369997521811683129833360027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd0a06f2e73e271a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P00AtanH2 = N3.frac (1224423710385452052822918571854168338292007316711162696344991477059481833693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_993e5fb61b8de672
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1804574684795578921 : Int) * (1224423710385452052822918571854168338292007316711162696344991477059481833693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2209564031225060350775344028043559684622704419210452505982523036310906642313464838080578385253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH2) = N3.frac (-2209564031225060350775344028043559684622704419210452505982523036310906642313464838080578385253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2209564031225060350775344028043559684622704419210452505982523036310906642313464838080578385253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467062816924619920105899295281804648806439100617514738836327074511627472369997521811683129833360027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH2)) = N3.frac (2467062816924619920105899295281804648806439100617514738836327074511627472369997521811683129833360027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467062816924619920105899295281804648806439100617514738836327074511627472369997521811683129833360027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467062816924619920105899295281804648806439100617514738836327074511627472369997521811683129833360027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH2)) = q11EdgeS000G001082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P00AtanDown ^ 2) 1 4 q11EdgeS000G001082P00AtanH2 q11EdgeS000G001082P00AtanH1 q11EdgeS000G001082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6408d780a0004777 : q11EdgeS000G001082P00AtanH0 = N3.frac (8947491375572033040518741857672314452609548427583908879651612448013076177821864918537525722934544883145931482401621979356973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanH0_exact : hsum (-q11EdgeS000G001082P00AtanDown ^ 2) 0 6 = q11EdgeS000G001082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge8 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (-1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P00AtanH0 = N3.frac (8947491375572033040518741857672314452609548427583908879651612448013076177821864918537525722934544883145931482401621979356973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6408d780a0004777
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P00AtanH1 = N3.frac (2467062816924619920105899295281804648806439100617514738836327074511627472369997521811683129833360027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd0a06f2e73e271a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1804574684795578921 : Int) * (2467062816924619920105899295281804648806439100617514738836327074511627472369997521811683129833360027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4451999105222639018073318121691942882144569350592306622222400267832466489820854195426181132702779473008483948085190867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH1) = N3.frac (-4451999105222639018073318121691942882144569350592306622222400267832466489820854195426181132702779473008483948085190867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4451999105222639018073318121691942882144569350592306622222400267832466489820854195426181132702779473008483948085190867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947491375572033040518741857672314452609548427583908879651612448013076177821864918537525722934544883145931482401621979356973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH1)) = N3.frac (8947491375572033040518741857672314452609548427583908879651612448013076177821864918537525722934544883145931482401621979356973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947491375572033040518741857672314452609548427583908879651612448013076177821864918537525722934544883145931482401621979356973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947491375572033040518741857672314452609548427583908879651612448013076177821864918537525722934544883145931482401621979356973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P00AtanDown ^ 2)) * q11EdgeS000G001082P00AtanH1)) = q11EdgeS000G001082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P00AtanDown ^ 2) 0 5 q11EdgeS000G001082P00AtanH1 q11EdgeS000G001082P00AtanH0 q11EdgeS000G001082P00AtanH1_exact hBridge33
theorem q11EdgeS000G001082P00AtanP0_exact : (q11EdgeS000G001082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_92863934c253547c : q11EdgeS000G001082P00AtanP1 = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanP1_exact : (q11EdgeS000G001082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G001082P00AtanP1 = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92863934c253547c
  have hBridge2 : q11EdgeS000G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge10 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1804574684795578921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P00AtanP0 * (q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1804574684795578921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1804574684795578921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P00AtanP0 * (q11EdgeS000G001082P00AtanDown ^ 2)) = q11EdgeS000G001082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00AtanDown ^ 2) 0 q11EdgeS000G001082P00AtanP0 q11EdgeS000G001082P00AtanP1 q11EdgeS000G001082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f952b7bda154d858 : q11EdgeS000G001082P00AtanP2 = N3.frac (3256489793005063016554217747539524241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanP2_exact : (q11EdgeS000G001082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G001082P00AtanP2 = N3.frac (3256489793005063016554217747539524241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f952b7bda154d858
  have hBridge2 : q11EdgeS000G001082P00AtanP1 = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92863934c253547c
  have hBridge3 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge10 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1804574684795578921 : Int) * (1804574684795578921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3256489793005063016554217747539524241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P00AtanP1 * (q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (3256489793005063016554217747539524241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3256489793005063016554217747539524241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3256489793005063016554217747539524241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P00AtanP1 * (q11EdgeS000G001082P00AtanDown ^ 2)) = q11EdgeS000G001082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00AtanDown ^ 2) 1 q11EdgeS000G001082P00AtanP1 q11EdgeS000G001082P00AtanP2 q11EdgeS000G001082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e32a91492309f20f : q11EdgeS000G001082P00AtanP3 = N3.frac (5876579041752131639264895642880538428299459944508123961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanP3_exact : (q11EdgeS000G001082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G001082P00AtanP3 = N3.frac (5876579041752131639264895642880538428299459944508123961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e32a91492309f20f
  have hBridge2 : q11EdgeS000G001082P00AtanP2 = N3.frac (3256489793005063016554217747539524241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f952b7bda154d858
  have hBridge3 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge10 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3256489793005063016554217747539524241 : Int) * (1804574684795578921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5876579041752131639264895642880538428299459944508123961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P00AtanP2 * (q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (5876579041752131639264895642880538428299459944508123961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5876579041752131639264895642880538428299459944508123961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5876579041752131639264895642880538428299459944508123961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P00AtanP2 * (q11EdgeS000G001082P00AtanDown ^ 2)) = q11EdgeS000G001082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00AtanDown ^ 2) 2 q11EdgeS000G001082P00AtanP2 q11EdgeS000G001082P00AtanP3 q11EdgeS000G001082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5aad53cbb63e6373 : q11EdgeS000G001082P00AtanP4 = N3.frac (10604725771946158172461225886060451392738854681416925539888896460626626081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanP4_exact : (q11EdgeS000G001082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G001082P00AtanP4 = N3.frac (10604725771946158172461225886060451392738854681416925539888896460626626081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5aad53cbb63e6373
  have hBridge2 : q11EdgeS000G001082P00AtanP3 = N3.frac (5876579041752131639264895642880538428299459944508123961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e32a91492309f20f
  have hBridge3 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge10 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5876579041752131639264895642880538428299459944508123961 : Int) * (1804574684795578921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10604725771946158172461225886060451392738854681416925539888896460626626081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P00AtanP3 * (q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (10604725771946158172461225886060451392738854681416925539888896460626626081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10604725771946158172461225886060451392738854681416925539888896460626626081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10604725771946158172461225886060451392738854681416925539888896460626626081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P00AtanP3 * (q11EdgeS000G001082P00AtanDown ^ 2)) = q11EdgeS000G001082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00AtanDown ^ 2) 3 q11EdgeS000G001082P00AtanP3 q11EdgeS000G001082P00AtanP4 q11EdgeS000G001082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5cbd0f4510f1923f : q11EdgeS000G001082P00AtanP5 = N3.frac (19137019667253290736229050794532193081718321441047994320614011097706162908132783565392438601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanP5_exact : (q11EdgeS000G001082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G001082P00AtanP5 = N3.frac (19137019667253290736229050794532193081718321441047994320614011097706162908132783565392438601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cbd0f4510f1923f
  have hBridge2 : q11EdgeS000G001082P00AtanP4 = N3.frac (10604725771946158172461225886060451392738854681416925539888896460626626081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5aad53cbb63e6373
  have hBridge3 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge10 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10604725771946158172461225886060451392738854681416925539888896460626626081 : Int) * (1804574684795578921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (19137019667253290736229050794532193081718321441047994320614011097706162908132783565392438601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P00AtanP4 * (q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (19137019667253290736229050794532193081718321441047994320614011097706162908132783565392438601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19137019667253290736229050794532193081718321441047994320614011097706162908132783565392438601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (19137019667253290736229050794532193081718321441047994320614011097706162908132783565392438601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P00AtanP4 * (q11EdgeS000G001082P00AtanDown ^ 2)) = q11EdgeS000G001082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00AtanDown ^ 2) 4 q11EdgeS000G001082P00AtanP4 q11EdgeS000G001082P00AtanP5 q11EdgeS000G001082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0261773a6028b65a : q11EdgeS000G001082P00AtanP6 = N3.frac (34534181233960401736319818766791285098236940963206735977955952193423815061391333594060955298070426327742329521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanP6_exact : (q11EdgeS000G001082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G001082P00AtanP6 = N3.frac (34534181233960401736319818766791285098236940963206735977955952193423815061391333594060955298070426327742329521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0261773a6028b65a
  have hBridge2 : q11EdgeS000G001082P00AtanP5 = N3.frac (19137019667253290736229050794532193081718321441047994320614011097706162908132783565392438601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cbd0f4510f1923f
  have hBridge3 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1343344589 : Int) * (1343344589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1804574684795578921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P00AtanDown ^ 2) = (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanDown) := pow_two q11EdgeS000G001082P00AtanDown
  have hBridge10 : (q11EdgeS000G001082P00AtanDown ^ 2) = N3.frac (1804574684795578921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19137019667253290736229050794532193081718321441047994320614011097706162908132783565392438601 : Int) * (1804574684795578921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (34534181233960401736319818766791285098236940963206735977955952193423815061391333594060955298070426327742329521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P00AtanP5 * (q11EdgeS000G001082P00AtanDown ^ 2)) = N3.frac (34534181233960401736319818766791285098236940963206735977955952193423815061391333594060955298070426327742329521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34534181233960401736319818766791285098236940963206735977955952193423815061391333594060955298070426327742329521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (34534181233960401736319818766791285098236940963206735977955952193423815061391333594060955298070426327742329521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P00AtanP5 * (q11EdgeS000G001082P00AtanDown ^ 2)) = q11EdgeS000G001082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P00AtanDown ^ 2) 5 q11EdgeS000G001082P00AtanP5 q11EdgeS000G001082P00AtanP6 q11EdgeS000G001082P00AtanP5_exact hBridge19
def q11EdgeS000G001082P00AtanSeries : QI := ⟨((188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Rat) / (45045 * 2 ^ 520)), ((188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G001082P00AtanShifted : QI := ⟨((188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Rat) / (45045 * 2 ^ 520)), ((188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G001082P00AtanPositive : QI := ⟨((4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G001082P00AtanValue : QI := ⟨((1725765482257 : Rat) / 1099511627776), ((1725765482259 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8bd16e4be0bbfc56 : q11EdgeS000G001082P00AtanSeries.lo = N3.frac (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bab176b48a9d39ba : q11EdgeS000G001082P00AtanSeries.hi = N3.frac (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanSeries_exact : atser q11EdgeS000G001082P00AtanRatio = q11EdgeS000G001082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082P00AtanRatio q11EdgeS000G001082P00AtanDown q11EdgeS000G001082P00AtanUp q11EdgeS000G001082P00AtanH0 q11EdgeS000G001082P00AtanP6 q11EdgeS000G001082P00AtanSeries
    q11EdgeS000G001082P00AtanDown_exact q11EdgeS000G001082P00AtanUp_exact q11EdgeS000G001082P00AtanH0_exact q11EdgeS000G001082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P00AtanDown = N3.frac (1343344589) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082P00AtanUp = N3.frac (671672295) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G001082P00AtanH0 = N3.frac (8947491375572033040518741857672314452609548427583908879651612448013076177821864918537525722934544883145931482401621979356973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6408d780a0004777
  have hBridge7 : q11EdgeS000G001082P00AtanP6 = N3.frac (34534181233960401736319818766791285098236940963206735977955952193423815061391333594060955298070426327742329521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0261773a6028b65a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1343344589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1343344589 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1343344589 : Int) * (8947491375572033040518741857672314452609548427583908879651612448013076177821864918537525722934544883145931482401621979356973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (12019564124498857364710069627591911755019533809928302336949045787163409684721804044206310973352434069951724354248967610792659378969097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanH0) = N3.frac (12019564124498857364710069627591911755019533809928302336949045787163409684721804044206310973352434069951724354248967610792659378969097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1343344589 : Int) * (34534181233960401736319818766791285098236940963206735977955952193423815061391333594060955298070426327742329521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (46391305496186048712751433313829725729072928082836216864338751659378563346456750795075706835833789348295798948290311869 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanP6) = N3.frac (46391305496186048712751433313829725729072928082836216864338751659378563346456750795075706835833789348295798948290311869) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (46391305496186048712751433313829725729072928082836216864338751659378563346456750795075706835833789348295798948290311869 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (46391305496186048712751433313829725729072928082836216864338751659378563346456750795075706835833789348295798948290311869 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanP6) / (13 : Rat)) = N3.frac (46391305496186048712751433313829725729072928082836216864338751659378563346456750795075706835833789348295798948290311869) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12019564124498857364710069627591911755019533809928302336949045787163409684721804044206310973352434069951724354248967610792659378969097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (46391305496186048712751433313829725729072928082836216864338751659378563346456750795075706835833789348295798948290311869 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanH0) - ((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanP6) / (13 : Rat))) = N3.frac (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12019564124498857364710069627591911755019533809928302336949045787163409684721804044206310973352434069951724354248967610792659378969097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (46391305496186048712751433313829725729072928082836216864338751659378563346456750795075706835833789348295798948290311869 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (188899898338064860470744950642656235331431630067677180666030062286550798073937422963343559395488253631507632991853667928732599169256031376662901528929798186021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanH0) + ((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanP6) / (13 : Rat))) = N3.frac (188899898338064860470744950642656235331431630067677180666030062286550798073937422963343559395488253631507632991853667928732599169256031376662901528929798186021) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((671672295 : Int) * 1099511627776 - (1343344589 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G001082P00AtanUp - q11EdgeS000G001082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((188899898338064860470744950642656235331431630067677180666030062286550798073937422963343559395488253631507632991853667928732599169256031376662901528929798186021 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanH0) + ((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P00AtanUp - q11EdgeS000G001082P00AtanDown)) = N3.frac (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082P00AtanSeries.lo = N3.frac (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bd16e4be0bbfc56
  have hBridge52 : q11EdgeS000G001082P00AtanSeries.hi = N3.frac (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bab176b48a9d39ba
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanH0) - ((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanP6) / (13 : Rat))) = q11EdgeS000G001082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanH0) + ((q11EdgeS000G001082P00AtanDown * q11EdgeS000G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P00AtanUp - q11EdgeS000G001082P00AtanDown)) = q11EdgeS000G001082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_062b297e447e34c2 : q11EdgeS000G001082P00AtanShifted.lo = N3.frac (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77d4cdb512cf3a82 : q11EdgeS000G001082P00AtanShifted.hi = N3.frac (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanShifted_exact : atanS q11EdgeS000G001082P00AtanReduced = q11EdgeS000G001082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082P00AtanReduced q11EdgeS000G001082P00AtanRatio q11EdgeS000G001082P00AtanIndex q11EdgeS000G001082P00AtanSeries q11EdgeS000G001082P00AtanShifted
    q11EdgeS000G001082P00AtanIndex_exact q11EdgeS000G001082P00AtanRatio_exact q11EdgeS000G001082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P00AtanSeries.lo = N3.frac (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bd16e4be0bbfc56
  have hBridge5 : q11EdgeS000G001082P00AtanSeries.hi = N3.frac (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bab176b48a9d39ba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082P00AtanSeries.lo) = N3.frac (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082P00AtanSeries.hi) = N3.frac (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082P00AtanShifted.lo = N3.frac (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_062b297e447e34c2
  have hBridge17 : q11EdgeS000G001082P00AtanShifted.hi = N3.frac (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d4cdb512cf3a82
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082P00AtanSeries.lo) = q11EdgeS000G001082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082P00AtanSeries.hi) = q11EdgeS000G001082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e359da82f768592e : q11EdgeS000G001082P00AtanPositive.lo = N3.frac (4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_818354c790817307 : q11EdgeS000G001082P00AtanPositive.hi = N3.frac (4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P00AtanPositive_exact : atanP q11EdgeS000G001082P00AtanMagnitude = q11EdgeS000G001082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082P00AtanMagnitude q11EdgeS000G001082P00AtanReduced q11EdgeS000G001082P00AtanShifted q11EdgeS000G001082P00AtanPositive
    q11EdgeS000G001082P00AtanReduced_exact q11EdgeS000G001082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P00AtanMagnitude = N3.frac (2695499337860077392951) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (2695499337860077392951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2692206071685077392950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082P00AtanShifted.lo = N3.frac (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_062b297e447e34c2
  have hBridge24 : q11EdgeS000G001082P00AtanShifted.hi = N3.frac (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d4cdb512cf3a82
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (188899898478684023919728820705240282547464806310122784002373687777001523320262292938479901753807442044002628832748072041096360497581485441136442340551639163941 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P00AtanShifted.hi) = N3.frac (4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (188899898338064860470744950642656235009939882979107863086662629421710798771462031349288576525620704632014189000908384918857950796927871192973014817277936933851 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P00AtanShifted.lo) = N3.frac (4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082P00AtanPositive.lo = N3.frac (4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e359da82f768592e
  have hBridge46 : q11EdgeS000G001082P00AtanPositive.hi = N3.frac (4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_818354c790817307
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P00AtanShifted.hi) = q11EdgeS000G001082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P00AtanShifted.lo) = q11EdgeS000G001082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082P00AtanValue_exact : atanI q11EdgeS000G001082P00AtanArgument = q11EdgeS000G001082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082P00AtanArgument q11EdgeS000G001082P00AtanMagnitude q11EdgeS000G001082P00AtanPositive q11EdgeS000G001082P00AtanValue
    q11EdgeS000G001082P00AtanMagnitude_exact q11EdgeS000G001082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P00AtanArgument = N3.frac (2695499337860077392951) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (2695499337860077392951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695499337860077392951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P00AtanPositive.lo = N3.frac (4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e359da82f768592e
  have hBridge10 : q11EdgeS000G001082P00AtanPositive.hi = N3.frac (4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_818354c790817307
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725765482257 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 664804090845198984115127962918826999710071810467293433627487561256018925835310622803033812539134935436558990602604956389799398419588346494981426854912210880112748749737951232 rfl
  have hInt13 : (4628671616061082005777618917438900761436174480756849583428097128333161554858084009321570129402156130841845202753877639602697539096860102296731109728277774763832996977435061807 : Int) * 1099511627776 < ((1725765482257 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2284193507808435226579754634953157076521901008812903635218009632261788011345660683691304213637272119740674823127913911582404428002599804106762243650356627519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G001082P00AtanPositive.lo) = N3.frac (1725765482257) 1099511627776 := root129_rdn_cert (1725765482257 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725765482259 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 664804107057484734130990454757054169910149252092189674813923682469750432041314882865892203214686702405528904975306335782002753941037787023701926501331494585878453218101428223 rfl
  have hInt17 : (4628671616063764103483880473998731280808464600444265055737123185406615051885752662387952028415075657506228903837362818324976500098584855721830841696144515806569689267949687249 : Int) * 1099511627776 ≤ (1725765482259 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2284193491596149476563892143114929906321823567188007394031573511048056505139656423628445822961720352771704908755212532190201072481150363578041744003937343814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G001082P00AtanPositive.hi) = N3.frac (1725765482259) 1099511627776 := root129_rup_cert (1725765482259 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082P00AtanValue.lo = N3.frac (1725765482257) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082P00AtanValue.hi = N3.frac (1725765482259) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725765482257 : Int) * 1099511627776 = (1725765482257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082P00AtanPositive.lo) = q11EdgeS000G001082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725765482259 : Int) * 1099511627776 = (1725765482259 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082P00AtanPositive.hi) = q11EdgeS000G001082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082P00 : EV := ⟨⟨((-544479701809 : Rat) / 1099511627776), ((-544479701807 : Rat) / 1099511627776)⟩, ⟨((6600843683 : Rat) / 8589934592), ((1689815982849 : Rat) / 2199023255552)⟩, ⟨((1725765482257 : Rat) / 1099511627776), ((1725765482259 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082P00AtU_exact : edge q11EdgeS000G001082P00U q11EdgeS000G001082Y = q11EdgeS000G001082P00 := by
  refine q11Edge082_exact q11EdgeS000G001082P00U q11EdgeS000G001082Y q11EdgeS000G001082P00LogArgument q11EdgeS000G001082P00AtanArgument q11EdgeS000G001082P00LogValue q11EdgeS000G001082P00AtanValue q11EdgeS000G001082P00
    q11EdgeS000G001082P00LogArgument_exact q11EdgeS000G001082P00AtanArgument_exact q11EdgeS000G001082P00LogValue_exact q11EdgeS000G001082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P00U = N3.frac (2695499337860077392951) (1250001654522545245000) := rfl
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
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (2695499337860077392951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695499337860077392951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082P00LogValue.lo = N3.frac (6600843683) (4294967296) := rfl
  have hBridge25 : q11EdgeS000G001082P00LogValue.hi = N3.frac (1689815982849) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (6600843683 : Int) * (8589934592 : Int) = (6600843683 : Int) * 2 * 4294967296 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.lo) = N3.frac (6600843683) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689815982849 : Int) * (2199023255552 : Int) = (1689815982849 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.hi) = N3.frac (1689815982849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082P00AtanValue.lo = N3.frac (1725765482257) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082P00AtanValue.hi = N3.frac (1725765482259) (1099511627776) := rfl
  have hInt38 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((6600843683 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-1989090909 : Int) * 8589934592 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1989090909) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10737432452240444643910615040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695499337860077392951 : Int) * (-1989090909 : Int) * (10737432452240444643910615040000 : Int) = (-5361593228152999456355254782459 : Int) * 1250001654522545245000 * 8589934592 := rfl
  have hBridge47 : (q11EdgeS000G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5361593228152999456355254782459) (10737432452240444643910615040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1725765482257 : Int) * (4294972980896177857564246016 : Int) = (17760640902186064865546875 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082P00AtanValue.lo) = N3.frac (17760640902186064865546875) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10737432452240444643910615040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (631613673661202626112389120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5361593228152999456355254782459 : Int) * 4294972980896177857564246016 + (17760640902186064865546875 : Int) * 10737432452240444643910615040000) * (631613673661202626112389120000 : Int) = (-312775977993972605540669858527 : Int) * 10737432452240444643910615040000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P00AtanValue.lo)) = N3.frac (-312775977993972605540669858527) (631613673661202626112389120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689815982849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509207272703 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509207272703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695499337860077392951 : Int) * (-509207272703 : Int) * (2748782707773553828841117450240000 : Int) = (-1372567866404472361489085146916553 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1372567866404472361489085146916553) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1725765482259 : Int) * (4294972980896177857564246016 : Int) = (17760640902206647779140625 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082P00AtanValue.hi) = N3.frac (17760640902206647779140625) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1372567866404472361489085146916553 : Int) * 4294972980896177857564246016 + (17760640902206647779140625 : Int) * 2748782707773553828841117450240000) * (2748782707773553828841117450240000 : Int) = (-1361201056227060106910435146916553 : Int) * 2748782707773553828841117450240000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P00AtanValue.hi)) = N3.frac (-1361201056227060106910435146916553) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (631613673661202626112389120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-544479701809 : Int) * 631613673661202626112389120000 ≤ (-312775977993972605540669858527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155468523227472259734514434048 rfl
  have hInt80 : (-312775977993972605540669858527 : Int) * 1099511627776 < ((-544479701809 : Int)+1) * 631613673661202626112389120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476145150433730366377874685951 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P00AtanValue.lo))) = N3.frac (-544479701809) 1099511627776 := root129_rdn_cert (-544479701809 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748782707773553828841117450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-544479701807 : Int)-1) * 2748782707773553828841117450240000 < (-1361201056227060106910435146916553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 906033107763164889479581764943871 rfl
  have hInt84 : (-1361201056227060106910435146916553 : Int) * 1099511627776 ≤ (-544479701807 : Int) * 2748782707773553828841117450240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1842749600010388939361535685296128 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P00AtanValue.hi))) = N3.frac (-544479701807) 1099511627776 := root129_rup_cert (-544479701807 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082P00.g.lo = N3.frac (-544479701809) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-544479701809 : Int) * 1099511627776 = (-544479701809 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P00AtanValue.lo))) = q11EdgeS000G001082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082P00.g.hi = N3.frac (-544479701807) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-544479701807 : Int) * 1099511627776 = (-544479701807 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P00AtanValue.hi))) = q11EdgeS000G001082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082P00.l.lo = N3.frac (6600843683) (8589934592) := rfl
  have hInt97 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6600843683 : Int) * 8589934592 = (6600843683 : Int) * 8589934592 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.lo) = q11EdgeS000G001082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082P00.l.hi = N3.frac (1689815982849) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689815982849 : Int) * 2199023255552 = (1689815982849 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P00LogValue.hi) = q11EdgeS000G001082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082P00.a.lo = N3.frac (1725765482257) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725765482257 : Int) * 1099511627776 = (1725765482257 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082P00AtanValue.lo = q11EdgeS000G001082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082P00.a.hi = N3.frac (1725765482259) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725765482259 : Int) * 1099511627776 = (1725765482259 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082P00AtanValue.hi = q11EdgeS000G001082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082P00_exact : edge (q11EdgeS000G001082X - pinnedEdge 0) q11EdgeS000G001082Y = q11EdgeS000G001082P00 := by
  rw [q11EdgeS000G001082P00U_exact]
  exact q11EdgeS000G001082P00AtU_exact

end Li2Lean.P0.Q11Data
end
