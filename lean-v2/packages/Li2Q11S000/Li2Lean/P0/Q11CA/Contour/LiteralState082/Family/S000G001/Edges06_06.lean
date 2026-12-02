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
def q11EdgeS000G001082P06U : Rat := ((1757998096968168459201 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082P06LogArgument : Rat := ((3090568154545801231833198527983638401558401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082P06AtanArgument : Rat := ((1757998096968168459201 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082P06U_exact : q11EdgeS000G001082X - pinnedEdge 6 = q11EdgeS000G001082P06U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 32 - (32 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (1757998096968168459201 : Int) * 1250001654522545245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G001082X - pinnedEdge 6) = N3.frac (1757998096968168459201) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082P06U = N3.frac (1757998096968168459201) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1757998096968168459201 : Int) * 1250001654522545245000 = (1757998096968168459201 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X - pinnedEdge 6) = q11EdgeS000G001082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082P06LogArgument_exact : q11EdgeS000G001082P06U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082P06LogArgument := by
  have hBridge1 : q11EdgeS000G001082P06U = N3.frac (1757998096968168459201) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1757998096968168459201 : Int) * (1757998096968168459201 : Int) * (1562504136309100557352723993072110025000000 : Int) = (3090557308943701832702573527983638401558401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082P06U * q11EdgeS000G001082P06U) = N3.frac (3090557308943701832702573527983638401558401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06U ^ 2) = (q11EdgeS000G001082P06U * q11EdgeS000G001082P06U) := pow_two q11EdgeS000G001082P06U
  have hBridge8 : (q11EdgeS000G001082P06U ^ 2) = N3.frac (3090557308943701832702573527983638401558401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3090557308943701832702573527983638401558401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (3090568154545801231833198527983638401558401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082P06U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (3090568154545801231833198527983638401558401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082P06LogArgument = N3.frac (3090568154545801231833198527983638401558401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3090568154545801231833198527983638401558401 : Int) * 1562504136309100557352723993072110025000000 = (3090568154545801231833198527983638401558401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082P06U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082P06AtanArgument_exact : q11EdgeS000G001082P06U / q11EdgeS000G001082Y = q11EdgeS000G001082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G001082P06U = N3.frac (1757998096968168459201) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1757998096968168459201 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (1757998096968168459201 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082P06U / q11EdgeS000G001082Y) = N3.frac (1757998096968168459201) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082P06AtanArgument = N3.frac (1757998096968168459201) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1757998096968168459201 : Int) * 3293266175000000000 = (1757998096968168459201 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082P06U / q11EdgeS000G001082Y) = q11EdgeS000G001082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082P06LogK : Int := 1
def q11EdgeS000G001082P06LogDown : Rat := ((1087394120563 : Rat) / 1099511627776)
def q11EdgeS000G001082P06LogUp : Rat := ((271848530141 : Rat) / 274877906944)
def q11EdgeS000G001082P06LogY : Rat := ((-12117507213 : Rat) / 2186905748339)
theorem q11EdgeS000G001082P06LogK_exact : logRed q11EdgeS000G001082P06LogArgument = q11EdgeS000G001082P06LogK := by
  have hBridge1 : q11EdgeS000G001082P06LogArgument = N3.frac (3090568154545801231833198527983638401558401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (266326791830280507012499387159904630001601 : Int) * 3090568154545801231833198527983638401558401 + (-526783310460424140626738846306594051650701 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082P06LogArgument.num = (3090568154545801231833198527983638401558401 : Int) ∧ q11EdgeS000G001082P06LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (266326791830280507012499387159904630001601) (-526783310460424140626738846306594051650701) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3090568154545801231833198527983638401558401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3090568154545801231833198527983638401558401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3090568154545801231833198527983638401558401 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3090568154545801231833198527983638401558401 : Int) * 1 * (3125008272618201114705447986144220050000000 : Int) = (3090568154545801231833198527983638401558401 : Int) * 1562504136309100557352723993072110025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082P06LogArgument / pow2z (1 : Int)) = N3.frac (3090568154545801231833198527983638401558401) (3125008272618201114705447986144220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3125008272618201114705447986144220050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125008272618201114705447986144220049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3090568154545801231833198527983638401558401 : Int) * 3 ≤ (4 : Int) * 3125008272618201114705447986144220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3228328626835400763322196360625964995324797 rfl
  have hBridge42 : (q11EdgeS000G001082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3125008272618201114705447986144220050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125008272618201114705447986144220049999999 rfl
  have hInt45 : (2 : Int) * 3125008272618201114705447986144220050000000 ≤ (3090568154545801231833198527983638401558401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3021687918401001466088699611662475104675203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G001082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G001082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3090568154545801231833198527983638401558401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G001082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G001082P06LogDown_exact : rdn (q11EdgeS000G001082P06LogArgument / pow2z q11EdgeS000G001082P06LogK) = q11EdgeS000G001082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P06LogArgument = N3.frac (3090568154545801231833198527983638401558401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125008272618201114705447986144220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090568154545801231833198527983638401558401 : Int) * 1 * (3125008272618201114705447986144220050000000 : Int) = (3090568154545801231833198527983638401558401 : Int) * 1562504136309100557352723993072110025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P06LogArgument / pow2z q11EdgeS000G001082P06LogK) = N3.frac (3090568154545801231833198527983638401558401) (3125008272618201114705447986144220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125008272618201114705447986144220050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087394120563 : Int) * 3125008272618201114705447986144220050000000 ≤ (3090568154545801231833198527983638401558401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1553691766869162341623775437158330487746176 rfl
  have hInt18 : (3090568154545801231833198527983638401558401 : Int) * 1099511627776 < ((1087394120563 : Int)+1) * 3125008272618201114705447986144220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1571316505749038773081672548985889562253823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082P06LogArgument / pow2z q11EdgeS000G001082P06LogK)) = N3.frac (1087394120563) 1099511627776 := root129_rdn_cert (1087394120563 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P06LogDown = N3.frac (1087394120563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087394120563 : Int) * 1099511627776 = (1087394120563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082P06LogArgument / pow2z q11EdgeS000G001082P06LogK)) = q11EdgeS000G001082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P06LogUp_exact : rup (q11EdgeS000G001082P06LogArgument / pow2z q11EdgeS000G001082P06LogK) = q11EdgeS000G001082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P06LogArgument = N3.frac (3090568154545801231833198527983638401558401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125008272618201114705447986144220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090568154545801231833198527983638401558401 : Int) * 1 * (3125008272618201114705447986144220050000000 : Int) = (3090568154545801231833198527983638401558401 : Int) * 1562504136309100557352723993072110025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P06LogArgument / pow2z q11EdgeS000G001082P06LogK) = N3.frac (3090568154545801231833198527983638401558401) (3125008272618201114705447986144220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125008272618201114705447986144220050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087394120564 : Int)-1) * 3125008272618201114705447986144220050000000 < (3090568154545801231833198527983638401558401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1553691766869162341623775437158330487746175 rfl
  have hInt18 : (3090568154545801231833198527983638401558401 : Int) * 1099511627776 ≤ (1087394120564 : Int) * 3125008272618201114705447986144220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1571316505749038773081672548985889562253824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082P06LogArgument / pow2z q11EdgeS000G001082P06LogK)) = N3.frac (1087394120564) 1099511627776 := root129_rup_cert (1087394120564 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P06LogUp = N3.frac (271848530141) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087394120564 : Int) * 274877906944 = (271848530141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082P06LogArgument / pow2z q11EdgeS000G001082P06LogK)) = q11EdgeS000G001082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P06LogY_exact : logCoordinate q11EdgeS000G001082P06LogDown = q11EdgeS000G001082P06LogY := by
  have hBridge1 : q11EdgeS000G001082P06LogDown = N3.frac (1087394120563) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087394120563 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12117507213 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082P06LogDown - (1 : Rat)) = N3.frac (-12117507213) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087394120563 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186905748339 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082P06LogDown + (1 : Rat)) = N3.frac (2186905748339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12117507213 : Int) * 1099511627776 * (2186905748339 : Int) = (-12117507213 : Int) * 1099511627776 * (2186905748339 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082P06LogDown - (1 : Rat)) / (q11EdgeS000G001082P06LogDown + (1 : Rat))) = N3.frac (-12117507213) (2186905748339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082P06LogDown = ((q11EdgeS000G001082P06LogDown - (1 : Rat)) / (q11EdgeS000G001082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082P06LogDown = N3.frac (-12117507213) (2186905748339) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt23 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12117507213 : Int) * 2186905748339 = (-12117507213 : Int) * 2186905748339 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082P06LogDown = q11EdgeS000G001082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082P06LogH0 : Rat := ((137615640408449592125349754797330890578159009780931752327177057279314691443396609403993542893388626919128291024211046803681076 : Rat) / 137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055)
def q11EdgeS000G001082P06LogH1 : Rat := ((28774727461792297339291751717972858064739647166080984553626818730892195352594220278713383569858887927 : Rat) / 86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365)
def q11EdgeS000G001082P06LogH2 : Rat := ((1203324076200192551435292847043736326147783286399387731173626167247584801696 : Rat) / 6016488436327404068835351374739412716688191939388049527859484745634612017855)
def q11EdgeS000G001082P06LogH3 : Rat := ((251607348179602838615857201085558573414073684526375 : Rat) / 1761209379716788434653984673261756730545610320486557)
def q11EdgeS000G001082P06LogH4 : Rat := ((52609445779129291577094452 : Rat) / 473473118459697998524633179)
def q11EdgeS000G001082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P06LogP1 : Rat := ((146833981057107027369 : Rat) / 4782556752118161601258921)
def q11EdgeS000G001082P06LogP2 : Rat := ((21560217993078865346593664552923715062161 : Rat) / 22872849087231018631869930821581256240852082084241)
def q11EdgeS000G001082P06LogP3 : Rat := ((3165772640382840204815653571607764344432581837964985763284409 : Rat) / 109390698842316437615188206813443867576148944352509991415626995375174763961)
def q11EdgeS000G001082P06LogP4 : Rat := ((464842999909081656178312035250397703316318377127109592027372173949807100093989921 : Rat) / 523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081)
def q11EdgeS000G001082P06LogP5 : Rat := ((68254748243178899548830792647058939952458483988452580047580428333444237623766677171643505890957147849 : Rat) / 2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601)
def q11EdgeS000G001082P06LogP6 : Rat := ((10022116410596539691941351263851573922504988782470424562072213478620651694874384560270019440877423120700259440819022479281 : Rat) / 11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521)
theorem q11EdgeS000G001082P06LogH6_exact : hsum (q11EdgeS000G001082P06LogY ^ 2) 6 0 = q11EdgeS000G001082P06LogH6 := by
  have hBridge1 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt2 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge6 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge8 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082P06LogH5_exact : hsum (q11EdgeS000G001082P06LogY ^ 2) 5 1 = q11EdgeS000G001082P06LogH5 := by
  have hBridge1 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt2 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge6 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge8 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146833981057107027369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782556752118161601258921 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH6)) = q11EdgeS000G001082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 5 0 q11EdgeS000G001082P06LogH6 q11EdgeS000G001082P06LogH5 q11EdgeS000G001082P06LogH6_exact hBridge32
theorem q11EdgeS000G001082P06LogH4_exact : hsum (q11EdgeS000G001082P06LogY ^ 2) 4 2 = q11EdgeS000G001082P06LogH4 := by
  have hBridge1 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt2 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge6 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge8 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P06LogH4 = N3.frac (52609445779129291577094452) (473473118459697998524633179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52608124273299777613848131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146833981057107027369 : Int) * (1 : Int) * (52608124273299777613848131 : Int) = (146833981057107027369 : Int) * 4782556752118161601258921 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH5) = N3.frac (146833981057107027369) (52608124273299777613848131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52608124273299777613848131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473473118459697998524633179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52608124273299777613848131 + (146833981057107027369 : Int) * 9) * (473473118459697998524633179 : Int) = (52609445779129291577094452 : Int) * 9 * 52608124273299777613848131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH5)) = N3.frac (52609445779129291577094452) (473473118459697998524633179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473473118459697998524633179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473473118459697998524633179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52609445779129291577094452 : Int) * 473473118459697998524633179 = (52609445779129291577094452 : Int) * 473473118459697998524633179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH5)) = q11EdgeS000G001082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 4 1 q11EdgeS000G001082P06LogH5 q11EdgeS000G001082P06LogH4 q11EdgeS000G001082P06LogH5_exact hBridge32
theorem q11EdgeS000G001082P06LogH3_exact : hsum (q11EdgeS000G001082P06LogY ^ 2) 3 3 = q11EdgeS000G001082P06LogH3 := by
  have hBridge1 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt2 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge6 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge8 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P06LogH3 = N3.frac (251607348179602838615857201085558573414073684526375) (1761209379716788434653984673261756730545610320486557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P06LogH4 = N3.frac (52609445779129291577094452) (473473118459697998524633179) := rfl
  have hInt19 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473473118459697998524633179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251601339959541204950569239037393818649372902926651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146833981057107027369 : Int) * (52609445779129291577094452 : Int) * (251601339959541204950569239037393818649372902926651 : Int) = (858317151661952183994578309250680671540228532 : Int) * 4782556752118161601258921 * 473473118459697998524633179 := rfl
  have hBridge23 : ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH4) = N3.frac (858317151661952183994578309250680671540228532) (251601339959541204950569239037393818649372902926651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251601339959541204950569239037393818649372902926651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1761209379716788434653984673261756730545610320486557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251601339959541204950569239037393818649372902926651 + (858317151661952183994578309250680671540228532 : Int) * 7) * (1761209379716788434653984673261756730545610320486557 : Int) = (251607348179602838615857201085558573414073684526375 : Int) * 7 * 251601339959541204950569239037393818649372902926651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH4)) = N3.frac (251607348179602838615857201085558573414073684526375) (1761209379716788434653984673261756730545610320486557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1761209379716788434653984673261756730545610320486557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1761209379716788434653984673261756730545610320486557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251607348179602838615857201085558573414073684526375 : Int) * 1761209379716788434653984673261756730545610320486557 = (251607348179602838615857201085558573414073684526375 : Int) * 1761209379716788434653984673261756730545610320486557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH4)) = q11EdgeS000G001082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 3 2 q11EdgeS000G001082P06LogH4 q11EdgeS000G001082P06LogH3 q11EdgeS000G001082P06LogH4_exact hBridge32
theorem q11EdgeS000G001082P06LogH2_exact : hsum (q11EdgeS000G001082P06LogY ^ 2) 2 4 = q11EdgeS000G001082P06LogH2 := by
  have hBridge1 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt2 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge6 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge8 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P06LogH2 = N3.frac (1203324076200192551435292847043736326147783286399387731173626167247584801696) (6016488436327404068835351374739412716688191939388049527859484745634612017855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P06LogH3 = N3.frac (251607348179602838615857201085558573414073684526375) (1761209379716788434653984673261756730545610320486557) := rfl
  have hInt19 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1761209379716788434653984673261756730545610320486557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1203297687265480813767070274947882543337638387877609905571896949126922403571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146833981057107027369 : Int) * (251607348179602838615857201085558573414073684526375 : Int) * (1203297687265480813767070274947882543337638387877609905571896949126922403571 : Int) = (5277786942347533644514419170756562028979704355565120345843624132479625 : Int) * 4782556752118161601258921 * 1761209379716788434653984673261756730545610320486557 := rfl
  have hBridge23 : ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH3) = N3.frac (5277786942347533644514419170756562028979704355565120345843624132479625) (1203297687265480813767070274947882543337638387877609905571896949126922403571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1203297687265480813767070274947882543337638387877609905571896949126922403571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6016488436327404068835351374739412716688191939388049527859484745634612017855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1203297687265480813767070274947882543337638387877609905571896949126922403571 + (5277786942347533644514419170756562028979704355565120345843624132479625 : Int) * 5) * (6016488436327404068835351374739412716688191939388049527859484745634612017855 : Int) = (1203324076200192551435292847043736326147783286399387731173626167247584801696 : Int) * 5 * 1203297687265480813767070274947882543337638387877609905571896949126922403571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH3)) = N3.frac (1203324076200192551435292847043736326147783286399387731173626167247584801696) (6016488436327404068835351374739412716688191939388049527859484745634612017855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6016488436327404068835351374739412716688191939388049527859484745634612017855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6016488436327404068835351374739412716688191939388049527859484745634612017855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1203324076200192551435292847043736326147783286399387731173626167247584801696 : Int) * 6016488436327404068835351374739412716688191939388049527859484745634612017855 = (1203324076200192551435292847043736326147783286399387731173626167247584801696 : Int) * 6016488436327404068835351374739412716688191939388049527859484745634612017855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH3)) = q11EdgeS000G001082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 2 3 q11EdgeS000G001082P06LogH3 q11EdgeS000G001082P06LogH2 q11EdgeS000G001082P06LogH3_exact hBridge32
theorem q11EdgeS000G001082P06LogH1_exact : hsum (q11EdgeS000G001082P06LogY ^ 2) 1 5 = q11EdgeS000G001082P06LogH1 := by
  have hBridge1 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt2 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge6 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge8 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P06LogH1 = N3.frac (28774727461792297339291751717972858064739647166080984553626818730892195352594220278713383569858887927) (86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P06LogH2 = N3.frac (1203324076200192551435292847043736326147783286399387731173626167247584801696) (6016488436327404068835351374739412716688191939388049527859484745634612017855) := rfl
  have hInt19 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6016488436327404068835351374739412716688191939388049527859484745634612017855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28774197395198466319633010320922287641455453416094830674945801115093280223274943973828046764130034455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146833981057107027369 : Int) * (1203324076200192551435292847043736326147783286399387731173626167247584801696 : Int) * (28774197395198466319633010320922287641455453416094830674945801115093280223274943973828046764130034455 : Int) = (176688864610339886247132350190141094731249995384626227005871932971709773092101628445601909617824 : Int) * 4782556752118161601258921 * 6016488436327404068835351374739412716688191939388049527859484745634612017855 := rfl
  have hBridge23 : ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH2) = N3.frac (176688864610339886247132350190141094731249995384626227005871932971709773092101628445601909617824) (28774197395198466319633010320922287641455453416094830674945801115093280223274943973828046764130034455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28774197395198466319633010320922287641455453416094830674945801115093280223274943973828046764130034455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28774197395198466319633010320922287641455453416094830674945801115093280223274943973828046764130034455 + (176688864610339886247132350190141094731249995384626227005871932971709773092101628445601909617824 : Int) * 3) * (86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365 : Int) = (28774727461792297339291751717972858064739647166080984553626818730892195352594220278713383569858887927 : Int) * 3 * 28774197395198466319633010320922287641455453416094830674945801115093280223274943973828046764130034455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH2)) = N3.frac (28774727461792297339291751717972858064739647166080984553626818730892195352594220278713383569858887927) (86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28774727461792297339291751717972858064739647166080984553626818730892195352594220278713383569858887927 : Int) * 86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365 = (28774727461792297339291751717972858064739647166080984553626818730892195352594220278713383569858887927 : Int) * 86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH2)) = q11EdgeS000G001082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 1 4 q11EdgeS000G001082P06LogH2 q11EdgeS000G001082P06LogH1 q11EdgeS000G001082P06LogH2_exact hBridge32
theorem q11EdgeS000G001082P06LogH0_exact : hsum (q11EdgeS000G001082P06LogY ^ 2) 0 6 = q11EdgeS000G001082P06LogH0 := by
  have hBridge1 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt2 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge6 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge8 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P06LogH0 = N3.frac (137615640408449592125349754797330890578159009780931752327177057279314691443396609403993542893388626919128291024211046803681076) (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P06LogH1 = N3.frac (28774727461792297339291751717972858064739647166080984553626818730892195352594220278713383569858887927) (86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365) := rfl
  have hInt19 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146833981057107027369 : Int) * (28774727461792297339291751717972858064739647166080984553626818730892195352594220278713383569858887927 : Int) * (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 : Int) = (1408369262349409187386668083720621314675968965544426178327107951998900570309523495634502803383357375394924607771697558021 : Int) * 4782556752118161601258921 * 86322592185595398958899030962766862924366360248284492024837403345279840669824831921484140292390103365 := rfl
  have hBridge23 : ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH1) = N3.frac (1408369262349409187386668083720621314675968965544426178327107951998900570309523495634502803383357375394924607771697558021) (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 + (1408369262349409187386668083720621314675968965544426178327107951998900570309523495634502803383357375394924607771697558021 : Int) * 1) * (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 : Int) = (137615640408449592125349754797330890578159009780931752327177057279314691443396609403993542893388626919128291024211046803681076 : Int) * 1 * 137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH1)) = N3.frac (137615640408449592125349754797330890578159009780931752327177057279314691443396609403993542893388626919128291024211046803681076) (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137615640408449592125349754797330890578159009780931752327177057279314691443396609403993542893388626919128291024211046803681076 : Int) * 137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 = (137615640408449592125349754797330890578159009780931752327177057279314691443396609403993542893388626919128291024211046803681076 : Int) * 137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P06LogY ^ 2) * q11EdgeS000G001082P06LogH1)) = q11EdgeS000G001082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 0 5 q11EdgeS000G001082P06LogH1 q11EdgeS000G001082P06LogH0 q11EdgeS000G001082P06LogH1_exact hBridge32
theorem q11EdgeS000G001082P06LogP0_exact : (q11EdgeS000G001082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P06LogP0 := by
  have hBridge1 : q11EdgeS000G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082P06LogP1_exact : (q11EdgeS000G001082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P06LogP1 := by
  have hBridge1 : q11EdgeS000G001082P06LogP1 = N3.frac (146833981057107027369) (4782556752118161601258921) := rfl
  have hBridge2 : q11EdgeS000G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt4 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge8 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge10 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (146833981057107027369 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 1 * 4782556752118161601258921 := rfl
  have hBridge15 : (q11EdgeS000G001082P06LogP0 * (q11EdgeS000G001082P06LogY ^ 2)) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146833981057107027369 : Int) * 4782556752118161601258921 = (146833981057107027369 : Int) * 4782556752118161601258921 := rfl
  have hBridge19 : (q11EdgeS000G001082P06LogP0 * (q11EdgeS000G001082P06LogY ^ 2)) = q11EdgeS000G001082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 0 q11EdgeS000G001082P06LogP0 q11EdgeS000G001082P06LogP1 q11EdgeS000G001082P06LogP0_exact hBridge19
theorem q11EdgeS000G001082P06LogP2_exact : (q11EdgeS000G001082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P06LogP2 := by
  have hBridge1 : q11EdgeS000G001082P06LogP2 = N3.frac (21560217993078865346593664552923715062161) (22872849087231018631869930821581256240852082084241) := rfl
  have hBridge2 : q11EdgeS000G001082P06LogP1 = N3.frac (146833981057107027369) (4782556752118161601258921) := rfl
  have hBridge3 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt4 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge8 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge10 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge9.trans hBridge8
  have hInt11 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22872849087231018631869930821581256240852082084241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146833981057107027369 : Int) * (146833981057107027369 : Int) * (22872849087231018631869930821581256240852082084241 : Int) = (21560217993078865346593664552923715062161 : Int) * 4782556752118161601258921 * 4782556752118161601258921 := rfl
  have hBridge15 : (q11EdgeS000G001082P06LogP1 * (q11EdgeS000G001082P06LogY ^ 2)) = N3.frac (21560217993078865346593664552923715062161) (22872849087231018631869930821581256240852082084241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22872849087231018631869930821581256240852082084241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22872849087231018631869930821581256240852082084241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21560217993078865346593664552923715062161 : Int) * 22872849087231018631869930821581256240852082084241 = (21560217993078865346593664552923715062161 : Int) * 22872849087231018631869930821581256240852082084241 := rfl
  have hBridge19 : (q11EdgeS000G001082P06LogP1 * (q11EdgeS000G001082P06LogY ^ 2)) = q11EdgeS000G001082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 1 q11EdgeS000G001082P06LogP1 q11EdgeS000G001082P06LogP2 q11EdgeS000G001082P06LogP1_exact hBridge19
theorem q11EdgeS000G001082P06LogP3_exact : (q11EdgeS000G001082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P06LogP3 := by
  have hBridge1 : q11EdgeS000G001082P06LogP3 = N3.frac (3165772640382840204815653571607764344432581837964985763284409) (109390698842316437615188206813443867576148944352509991415626995375174763961) := rfl
  have hBridge2 : q11EdgeS000G001082P06LogP2 = N3.frac (21560217993078865346593664552923715062161) (22872849087231018631869930821581256240852082084241) := rfl
  have hBridge3 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt4 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge8 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge10 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge9.trans hBridge8
  have hInt11 : (22872849087231018631869930821581256240852082084241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109390698842316437615188206813443867576148944352509991415626995375174763961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21560217993078865346593664552923715062161 : Int) * (146833981057107027369 : Int) * (109390698842316437615188206813443867576148944352509991415626995375174763961 : Int) = (3165772640382840204815653571607764344432581837964985763284409 : Int) * 22872849087231018631869930821581256240852082084241 * 4782556752118161601258921 := rfl
  have hBridge15 : (q11EdgeS000G001082P06LogP2 * (q11EdgeS000G001082P06LogY ^ 2)) = N3.frac (3165772640382840204815653571607764344432581837964985763284409) (109390698842316437615188206813443867576148944352509991415626995375174763961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109390698842316437615188206813443867576148944352509991415626995375174763961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109390698842316437615188206813443867576148944352509991415626995375174763961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3165772640382840204815653571607764344432581837964985763284409 : Int) * 109390698842316437615188206813443867576148944352509991415626995375174763961 = (3165772640382840204815653571607764344432581837964985763284409 : Int) * 109390698842316437615188206813443867576148944352509991415626995375174763961 := rfl
  have hBridge19 : (q11EdgeS000G001082P06LogP2 * (q11EdgeS000G001082P06LogY ^ 2)) = q11EdgeS000G001082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 2 q11EdgeS000G001082P06LogP2 q11EdgeS000G001082P06LogP3 q11EdgeS000G001082P06LogP2_exact hBridge19
theorem q11EdgeS000G001082P06LogP4_exact : (q11EdgeS000G001082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P06LogP4 := by
  have hBridge1 : q11EdgeS000G001082P06LogP4 = N3.frac (464842999909081656178312035250397703316318377127109592027372173949807100093989921) (523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081) := rfl
  have hBridge2 : q11EdgeS000G001082P06LogP3 = N3.frac (3165772640382840204815653571607764344432581837964985763284409) (109390698842316437615188206813443867576148944352509991415626995375174763961) := rfl
  have hBridge3 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt4 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge8 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge10 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge9.trans hBridge8
  have hInt11 : (109390698842316437615188206813443867576148944352509991415626995375174763961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3165772640382840204815653571607764344432581837964985763284409 : Int) * (146833981057107027369 : Int) * (523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081 : Int) = (464842999909081656178312035250397703316318377127109592027372173949807100093989921 : Int) * 109390698842316437615188206813443867576148944352509991415626995375174763961 * 4782556752118161601258921 := rfl
  have hBridge15 : (q11EdgeS000G001082P06LogP3 * (q11EdgeS000G001082P06LogY ^ 2)) = N3.frac (464842999909081656178312035250397703316318377127109592027372173949807100093989921) (523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464842999909081656178312035250397703316318377127109592027372173949807100093989921 : Int) * 523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081 = (464842999909081656178312035250397703316318377127109592027372173949807100093989921 : Int) * 523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081 := rfl
  have hBridge19 : (q11EdgeS000G001082P06LogP3 * (q11EdgeS000G001082P06LogY ^ 2)) = q11EdgeS000G001082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 3 q11EdgeS000G001082P06LogP3 q11EdgeS000G001082P06LogP4 q11EdgeS000G001082P06LogP3_exact hBridge19
theorem q11EdgeS000G001082P06LogP5_exact : (q11EdgeS000G001082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P06LogP5 := by
  have hBridge1 : q11EdgeS000G001082P06LogP5 = N3.frac (68254748243178899548830792647058939952458483988452580047580428333444237623766677171643505890957147849) (2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601) := rfl
  have hBridge2 : q11EdgeS000G001082P06LogP4 = N3.frac (464842999909081656178312035250397703316318377127109592027372173949807100093989921) (523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081) := rfl
  have hBridge3 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt4 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge8 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge10 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge9.trans hBridge8
  have hInt11 : (523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464842999909081656178312035250397703316318377127109592027372173949807100093989921 : Int) * (146833981057107027369 : Int) * (2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601 : Int) = (68254748243178899548830792647058939952458483988452580047580428333444237623766677171643505890957147849 : Int) * 523167225367244842175145642198587048026462789383542375908105474819877822241362617705964486620546081 * 4782556752118161601258921 := rfl
  have hBridge15 : (q11EdgeS000G001082P06LogP4 * (q11EdgeS000G001082P06LogY ^ 2)) = N3.frac (68254748243178899548830792647058939952458483988452580047580428333444237623766677171643505890957147849) (2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68254748243178899548830792647058939952458483988452580047580428333444237623766677171643505890957147849 : Int) * 2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601 = (68254748243178899548830792647058939952458483988452580047580428333444237623766677171643505890957147849 : Int) * 2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601 := rfl
  have hBridge19 : (q11EdgeS000G001082P06LogP4 * (q11EdgeS000G001082P06LogY ^ 2)) = q11EdgeS000G001082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 4 q11EdgeS000G001082P06LogP4 q11EdgeS000G001082P06LogP5 q11EdgeS000G001082P06LogP4_exact hBridge19
theorem q11EdgeS000G001082P06LogP6_exact : (q11EdgeS000G001082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P06LogP6 := by
  have hBridge1 : q11EdgeS000G001082P06LogP6 = N3.frac (10022116410596539691941351263851573922504988782470424562072213478620651694874384560270019440877423120700259440819022479281) (11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521) := rfl
  have hBridge2 : q11EdgeS000G001082P06LogP5 = N3.frac (68254748243178899548830792647058939952458483988452580047580428333444237623766677171643505890957147849) (2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601) := rfl
  have hBridge3 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hInt4 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge8 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge10 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge9.trans hBridge8
  have hInt11 : (2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68254748243178899548830792647058939952458483988452580047580428333444237623766677171643505890957147849 : Int) * (146833981057107027369 : Int) * (11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521 : Int) = (10022116410596539691941351263851573922504988782470424562072213478620651694874384560270019440877423120700259440819022479281 : Int) * 2502076946167040776657497602349948544669896978399385598199976912206594409869569088736325607101549882940961747265514092838601 * 4782556752118161601258921 := rfl
  have hBridge15 : (q11EdgeS000G001082P06LogP5 * (q11EdgeS000G001082P06LogY ^ 2)) = N3.frac (10022116410596539691941351263851573922504988782470424562072213478620651694874384560270019440877423120700259440819022479281) (11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10022116410596539691941351263851573922504988782470424562072213478620651694874384560270019440877423120700259440819022479281 : Int) * 11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521 = (10022116410596539691941351263851573922504988782470424562072213478620651694874384560270019440877423120700259440819022479281 : Int) * 11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521 := rfl
  have hBridge19 : (q11EdgeS000G001082P06LogP5 * (q11EdgeS000G001082P06LogY ^ 2)) = q11EdgeS000G001082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06LogY ^ 2) 5 q11EdgeS000G001082P06LogP5 q11EdgeS000G001082P06LogP6 q11EdgeS000G001082P06LogP5_exact hBridge19
def q11EdgeS000G001082P06LogPositive : QI := ⟨((749938610527 : Rat) / 1099511627776), ((749938610529 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P06LogPositive_exact : logPos q11EdgeS000G001082P06LogArgument q11EdgeS000G001082P06LogK = q11EdgeS000G001082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082P06LogArgument q11EdgeS000G001082P06LogK q11EdgeS000G001082P06LogDown q11EdgeS000G001082P06LogUp q11EdgeS000G001082P06LogY q11EdgeS000G001082P06LogH0 q11EdgeS000G001082P06LogP6 q11EdgeS000G001082P06LogPositive
    q11EdgeS000G001082P06LogDown_exact q11EdgeS000G001082P06LogUp_exact q11EdgeS000G001082P06LogY_exact q11EdgeS000G001082P06LogH0_exact q11EdgeS000G001082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P06LogDown = N3.frac (1087394120563) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082P06LogUp = N3.frac (271848530141) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G001082P06LogY = N3.frac (-12117507213) (2186905748339) := rfl
  have hBridge7 : q11EdgeS000G001082P06LogH0 = N3.frac (137615640408449592125349754797330890578159009780931752327177057279314691443396609403993542893388626919128291024211046803681076) (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055) := rfl
  have hBridge8 : q11EdgeS000G001082P06LogP6 = N3.frac (10022116410596539691941351263851573922504988782470424562072213478620651694874384560270019440877423120700259440819022479281) (11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087394120563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087394120562 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186905748339 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186905748338 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12117507213 : Int) * 1 < (0 : Int) * 2186905748339 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12117507212 rfl
  have hBridge16 : q11EdgeS000G001082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082P06LogY) = N3.frac (12117507213) (2186905748339) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12117507213) (2186905748339))
  have hInt18 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12117507213 : Int) * (137615640408449592125349754797330890578159009780931752327177057279314691443396609403993542893388626919128291024211046803681076 : Int) * (300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 : Int) = (-1667558515271002198725833653904438419728555541281378058685297527510209929262227795672635387016061576704703034158240517277886033381601188 : Int) * 2186905748339 * 137614232039187242716162368129247169956844333811966207900998730171362692542826299880497908390585243561752896099603275106123055 := rfl
  have hBridge22 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0) = N3.frac (-1667558515271002198725833653904438419728555541281378058685297527510209929262227795672635387016061576704703034158240517277886033381601188) (300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1667558515271002198725833653904438419728555541281378058685297527510209929262227795672635387016061576704703034158240517277886033381601188 : Int) * (300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 : Int) = (-3335117030542004397451667307808876839457111082562756117370595055020419858524455591345270774032123153409406068316481034555772066763202376 : Int) * 1 * 300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) = N3.frac (-3335117030542004397451667307808876839457111082562756117370595055020419858524455591345270774032123153409406068316481034555772066763202376) (300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26169224914144405058696688716051487751505462211955365627487584476497138554190869691507983837190004821672844548775018923925197024943537144924397334349810661535619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12117507213 : Int) * (10022116410596539691941351263851573922504988782470424562072213478620651694874384560270019440877423120700259440819022479281 : Int) * (26169224914144405058696688716051487751505462211955365627487584476497138554190869691507983837190004821672844548775018923925197024943537144924397334349810661535619 : Int) = (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853 : Int) * 2186905748339 * 11966324993210370804694767766123207189443856624192245815930066842961558622428066944979683295817050540941220488024408987234013332645557903192064409521 := rfl
  have hBridge32 : ((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) = N3.frac (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853) (26169224914144405058696688716051487751505462211955365627487584476497138554190869691507983837190004821672844548775018923925197024943537144924397334349810661535619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186905748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12117507213 : Int) * (-12117507213 : Int) * (4782556752118161601258921 : Int) = (146833981057107027369 : Int) * 2186905748339 * 2186905748339 := rfl
  have hBridge37 : (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) = N3.frac (146833981057107027369) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082P06LogY ^ 2) = (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogY) := pow_two q11EdgeS000G001082P06LogY
  have hBridge39 : (q11EdgeS000G001082P06LogY ^ 2) = N3.frac (146833981057107027369) (4782556752118161601258921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4782556752118161601258921 - (146833981057107027369 : Int) * 1) * (4782556752118161601258921 : Int) = (4782409918137104494231552 : Int) * 1 * 4782556752118161601258921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2)) = N3.frac (4782409918137104494231552) (4782556752118161601258921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26169224914144405058696688716051487751505462211955365627487584476497138554190869691507983837190004821672844548775018923925197024943537144924397334349810661535619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4782556752118161601258921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26168421467018843857149621461143329317834017469557854114532407104779118399015220959569863359813271576496420416387167157919085693829626832200544542049304919932928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4782409918137104494231552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853 : Int) * 4782556752118161601258921 * (26168421467018843857149621461143329317834017469557854114532407104779118399015220959569863359813271576496420416387167157919085693829626832200544542049304919932928 : Int) = (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853 : Int) * 26169224914144405058696688716051487751505462211955365627487584476497138554190869691507983837190004821672844548775018923925197024943537144924397334349810661535619 * (4782409918137104494231552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))) = N3.frac (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853) (26168421467018843857149621461143329317834017469557854114532407104779118399015220959569863359813271576496420416387167157919085693829626832200544542049304919932928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26168421467018843857149621461143329317834017469557854114532407104779118399015220959569863359813271576496420416387167157919085693829626832200544542049304919932928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13084210733509421928574810730571664658917008734778927057266203552389559199507610479784931679906635788248210208193583578959542846914813416100272271024652459966464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853 : Int) * (13084210733509421928574810730571664658917008734778927057266203552389559199507610479784931679906635788248210208193583578959542846914813416100272271024652459966464 : Int) = (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853 : Int) * 1 * 26168421467018843857149621461143329317834017469557854114532407104779118399015220959569863359813271576496420416387167157919085693829626832200544542049304919932928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2)))) = N3.frac (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853) (13084210733509421928574810730571664658917008734778927057266203552389559199507610479784931679906635788248210208193583578959542846914813416100272271024652459966464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G001082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G001082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G001082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271848530141 : Int) * 1099511627776 - (1087394120563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G001082P06LogUp - q11EdgeS000G001082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087394120563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087394120563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087394120563 : Int) = (1 : Int) * 1099511627776 * (1087394120563 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082P06LogUp - q11EdgeS000G001082P06LogDown) / q11EdgeS000G001082P06LogDown) = N3.frac (1) (1087394120563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13084210733509421928574810730571664658917008734778927057266203552389559199507610479784931679906635788248210208193583578959542846914813416100272271024652459966464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3335117030542004397451667307808876839457111082562756117370595055020419858524455591345270774032123153409406068316481034555772066763202376 : Int) * 13084210733509421928574810730571664658917008734778927057266203552389559199507610479784931679906635788248210208193583578959542846914813416100272271024652459966464 - (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853 : Int) * 300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645) * (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 : Int) = (-7974948382506025139823982374587358425917302440804551311565265103603871239963013225529939338815726995845267561374774477523402301401550316645235024208431720745691 : Int) * 300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 * 13084210733509421928574810730571664658917008734778927057266203552389559199507610479784931679906635788248210208193583578959542846914813416100272271024652459966464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))))) = N3.frac (-7974948382506025139823982374587358425917302440804551311565265103603871239963013225529939338815726995845267561374774477523402301401550316645235024208431720745691) (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7974948382506025139823982374587358425917302440804551311565265103603871239963013225529939338815726995845267561374774477523402301401550316645235024208431720745691 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520) * (68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 : Int) = (46809736204683934269737593404862312734305467143960387014328502416260841878644547522584397393465334789357331062074404385807101338257635558116032323498997611656256073248696703509 : Int) * 719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))))) + ((q11EdgeS000G001082P06LogK : Rat) * L2.lo)) = N3.frac (46809736204683934269737593404862312734305467143960387014328502416260841878644547522584397393465334789357331062074404385807101338257635558116032323498997611656256073248696703509) (68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13084210733509421928574810730571664658917008734778927057266203552389559199507610479784931679906635788248210208193583578959542846914813416100272271024652459966464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3335117030542004397451667307808876839457111082562756117370595055020419858524455591345270774032123153409406068316481034555772066763202376 : Int) * 13084210733509421928574810730571664658917008734778927057266203552389559199507610479784931679906635788248210208193583578959542846914813416100272271024652459966464 + (121443067894929239349940121912688113167356904600069457590082413054061568203401030038007793802482401713938363385095851520296660553853 : Int) * 300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645) * (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 : Int) = (-7974948382506025139823982361228620957475086112311137901169572655194611733955372890620873902868954493471154257193917159250338112868330344284691356975799059821861 : Int) * 300949355099755567005531090643921685687170576169989880402713682430892666842755524146250704620837089173585799003303414626971329235795855645 * 13084210733509421928574810730571664658917008734778927057266203552389559199507610479784931679906635788248210208193583578959542846914813416100272271024652459966464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))))) = N3.frac (-7974948382506025139823982361228620957475086112311137901169572655194611733955372890620873902868954493471154257193917159250338112868330344284691356975799059821861) (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087394120563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7974948382506025139823982361228620957475086112311137901169572655194611733955372890620873902868954493471154257193917159250338112868330344284691356975799059821861 : Int) * 1087394120563 + (1 : Int) * 719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520) * (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 : Int) = (-7974948381844230509216242980552682302536536239050804378520697917028541167200857033122834324894434123621067151583991182280498721232889756202826718241661723030821 : Int) * 719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 * 1087394120563 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))))) + ((q11EdgeS000G001082P06LogUp - q11EdgeS000G001082P06LogDown) / q11EdgeS000G001082P06LogDown)) = N3.frac (-7974948381844230509216242980552682302536536239050804378520697917028541167200857033122834324894434123621067151583991182280498721232889756202826718241661723030821) (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7974948381844230509216242980552682302536536239050804378520697917028541167200857033122834324894434123621067151583991182280498721232889756202826718241661723030821 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520) * (68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 : Int) = (46809736204747047924000839081320451613075568766726422903885864273387857093651547242946920545806625401445760670627875785457346541430253246989817644023888962936505189660511954411 : Int) * 719631590343018206071614590181441556240435480412840988149641195381425755972918576388171242394864968353651561450647096842774856580314737885514974906355885298155520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))))) + ((q11EdgeS000G001082P06LogUp - q11EdgeS000G001082P06LogDown) / q11EdgeS000G001082P06LogDown)) + ((q11EdgeS000G001082P06LogK : Rat) * L2.hi)) = N3.frac (46809736204747047924000839081320451613075568766726422903885864273387857093651547242946920545806625401445760670627875785457346541430253246989817644023888962936505189660511954411) (68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749938610527 : Int) * 68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 ≤ (46809736204683934269737593404862312734305467143960387014328502416260841878644547522584397393465334789357331062074404385807101338257635558116032323498997611656256073248696703509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34299591438379611429484969073466055676640139968724248374393572898416052495837097894603534244127297555550550184194245356835329603084575807080159578309387367560400945705841065984 rfl
  have hInt115 : (46809736204683934269737593404862312734305467143960387014328502416260841878644547522584397393465334789357331062074404385807101338257635558116032323498997611656256073248696703509 : Int) * 1099511627776 < ((749938610527 : Int)+1) * 68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34329825060092431233289554678883946253638207086028195716415409510243477759758927227864578929821464227443869052050633110989115795276128413263904648447269784439599054294158934015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))))) + ((q11EdgeS000G001082P06LogK : Rat) * L2.lo))) = N3.frac (749938610527) 1099511627776 := root129_rdn_cert (749938610527 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749938610529 : Int)-1) * 68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 < (46809736204747047924000839081320451613075568766726422903885864273387857093651547242946920545806625401445760670627875785457346541430253246989817644023888962936505189660511954411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35064371673780504498192966241102017874785013448022899937563436326421408010015716829394687464195157528777962312851507306871598809270693571833287723243657760301103823945713319935 rfl
  have hInt119 : (46809736204747047924000839081320451613075568766726422903885864273387857093651547242946920545806625401445760670627875785457346541430253246989817644023888962936505189660511954411 : Int) * 1099511627776 ≤ (749938610529 : Int) * 68629416498472042662774523752350001930278347054752444090808982408659530255596025122468113173948761782994419236244878467824445398360704220344064226756657152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33565044824691538164581557511247984055493333606729544153245546082238122245580308293073425709753604254216456923393371160952846589090010648510776503512999391698896176054286680064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))))) + ((q11EdgeS000G001082P06LogUp - q11EdgeS000G001082P06LogDown) / q11EdgeS000G001082P06LogDown)) + ((q11EdgeS000G001082P06LogK : Rat) * L2.hi))) = N3.frac (749938610529) 1099511627776 := root129_rup_cert (749938610529 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082P06LogPositive.lo = N3.frac (749938610527) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G001082P06LogPositive.hi = N3.frac (749938610529) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749938610527 : Int) * 1099511627776 = (749938610527 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))))) + ((q11EdgeS000G001082P06LogK : Rat) * L2.lo))) = q11EdgeS000G001082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749938610529 : Int) * 1099511627776 = (749938610529 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082P06LogY * q11EdgeS000G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P06LogY) * q11EdgeS000G001082P06LogP6) / ((1 : Rat) - (q11EdgeS000G001082P06LogY ^ 2))))) + ((q11EdgeS000G001082P06LogUp - q11EdgeS000G001082P06LogDown) / q11EdgeS000G001082P06LogDown)) + ((q11EdgeS000G001082P06LogK : Rat) * L2.hi))) = q11EdgeS000G001082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082P06LogValue : QI := ⟨((749938610527 : Rat) / 1099511627776), ((749938610529 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P06LogValue_exact : logI q11EdgeS000G001082P06LogArgument = q11EdgeS000G001082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082P06LogArgument q11EdgeS000G001082P06LogK q11EdgeS000G001082P06LogPositive q11EdgeS000G001082P06LogValue q11EdgeS000G001082P06LogK_exact q11EdgeS000G001082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P06LogArgument = N3.frac (3090568154545801231833198527983638401558401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (3090568154545801231833198527983638401558401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3090568154545801231833198527983638401558400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P06LogPositive.lo = N3.frac (749938610527) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082P06LogPositive.hi = N3.frac (749938610529) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G001082P06LogValue.lo = N3.frac (749938610527) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082P06LogValue.hi = N3.frac (749938610529) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749938610527 : Int) * 1099511627776 = (749938610527 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082P06LogPositive.lo = q11EdgeS000G001082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749938610529 : Int) * 1099511627776 = (749938610529 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G001082P06LogPositive.hi = q11EdgeS000G001082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082P06AtanMagnitude : Rat := ((1757998096968168459201 : Rat) / 3293266175000000000)
def q11EdgeS000G001082P06AtanReduced : Rat := ((3293266175000000000 : Rat) / 1757998096968168459201)
def q11EdgeS000G001082P06AtanRatio : Rat := ((3293266175000000000 : Rat) / 1757998096968168459201)
def q11EdgeS000G001082P06AtanDown : Rat := ((514930087 : Rat) / 274877906944)
def q11EdgeS000G001082P06AtanUp : Rat := ((2059720349 : Rat) / 1099511627776)
def q11EdgeS000G001082P06AtanIndex : Nat := 0
theorem q11EdgeS000G001082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082P06AtanArgument = q11EdgeS000G001082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082P06AtanArgument = N3.frac (1757998096968168459201) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (1757998096968168459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757998096968168459201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082P06AtanMagnitude = N3.frac (1757998096968168459201) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757998096968168459201 : Int) * 3293266175000000000 = (1757998096968168459201 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082P06AtanArgument = q11EdgeS000G001082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082P06AtanMagnitude = q11EdgeS000G001082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G001082P06AtanMagnitude = N3.frac (1757998096968168459201) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (1757998096968168459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1754704830793168459200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (1757998096968168459201 : Int) = (3293266175000000000 : Int) * 1 * (1757998096968168459201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082P06AtanMagnitude) = N3.frac (3293266175000000000) (1757998096968168459201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082P06AtanReduced = N3.frac (3293266175000000000) (1757998096968168459201) := rfl
  have hInt14 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 1757998096968168459201 = (3293266175000000000 : Int) * 1757998096968168459201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082P06AtanMagnitude) = q11EdgeS000G001082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082P06AtanIndex_exact : atIdx q11EdgeS000G001082P06AtanReduced = q11EdgeS000G001082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G001082P06AtanReduced = N3.frac (3293266175000000000) (1757998096968168459201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1757998096968168459201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1757998096968168459200 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 1757998096968168459201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1731651967568168459200 rfl
  have hBridge13 : q11EdgeS000G001082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082P06AtanIndex]
theorem q11EdgeS000G001082P06AtanRatio_exact : (q11EdgeS000G001082P06AtanReduced - (q11EdgeS000G001082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082P06AtanReduced * ((q11EdgeS000G001082P06AtanIndex : Rat) / 4)) = q11EdgeS000G001082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G001082P06AtanReduced = N3.frac (3293266175000000000) (1757998096968168459201) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 1757998096968168459201) * (1757998096968168459201 : Int) = (3293266175000000000 : Int) * 1757998096968168459201 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082P06AtanReduced - ((q11EdgeS000G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (1757998096968168459201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1757998096968168459201 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082P06AtanReduced * ((q11EdgeS000G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082P06AtanReduced * ((q11EdgeS000G001082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (1757998096968168459201 : Int) = (3293266175000000000 : Int) * 1757998096968168459201 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P06AtanReduced - ((q11EdgeS000G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P06AtanReduced * ((q11EdgeS000G001082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (1757998096968168459201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082P06AtanRatio = N3.frac (3293266175000000000) (1757998096968168459201) := rfl
  have hInt35 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1757998096968168459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 1757998096968168459201 = (3293266175000000000 : Int) * 1757998096968168459201 := rfl
  have hBridge38 : ((q11EdgeS000G001082P06AtanReduced - ((q11EdgeS000G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P06AtanReduced * ((q11EdgeS000G001082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082P06AtanDown_exact : rdn q11EdgeS000G001082P06AtanRatio = q11EdgeS000G001082P06AtanDown := by
  have hBridge1 : q11EdgeS000G001082P06AtanRatio = N3.frac (3293266175000000000) (1757998096968168459201) := rfl
  have hInt2 : 0 < (1757998096968168459201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2059720348 : Int) * 1757998096968168459201 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703277593091892478052 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((2059720348 : Int)+1) * 1757998096968168459201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054720503876275981148 rfl
  have hBridge5 : (rdn q11EdgeS000G001082P06AtanRatio) = N3.frac (2059720348) 1099511627776 := root129_rdn_cert (2059720348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2059720348 : Int) * 274877906944 = (514930087 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082P06AtanRatio) = q11EdgeS000G001082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082P06AtanUp_exact : rup q11EdgeS000G001082P06AtanRatio = q11EdgeS000G001082P06AtanUp := by
  have hBridge1 : q11EdgeS000G001082P06AtanRatio = N3.frac (3293266175000000000) (1757998096968168459201) := rfl
  have hInt2 : 0 < (1757998096968168459201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2059720349 : Int)-1) * 1757998096968168459201 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703277593091892478051 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (2059720349 : Int) * 1757998096968168459201 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1054720503876275981149 rfl
  have hBridge5 : (rup q11EdgeS000G001082P06AtanRatio) = N3.frac (2059720349) 1099511627776 := root129_rup_cert (2059720349 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P06AtanUp = N3.frac (2059720349) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2059720349 : Int) * 1099511627776 = (2059720349 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082P06AtanRatio) = q11EdgeS000G001082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082P06AtanH0 : Rat := ((1218998140770817558580692789738768711919974353761413370825337295313931595544171619038874488736541709435125085052926179 : Rat) / (495 * 2 ^ 380))
def q11EdgeS000G001082P06AtanH1 : Rat := ((5377763654310651243603651501405041851468765772735379970707097613664343187759858382852441431789 : Rat) / (495 * 2 ^ 304))
def q11EdgeS000G001082P06AtanH2 : Rat := ((42704448476884606757948881545207232262544478955610377155799561715674179 : Rat) / (495 * 2 ^ 228))
def q11EdgeS000G001082P06AtanH3 : Rat := ((565188543667664889417653450303374860673616048479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G001082P06AtanH4 : Rat := ((831134114608107077162375 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G001082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P06AtanP1 : Rat := ((265152994497827569 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G001082P06AtanP2 : Rat := ((70306110491164977080015460456449761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G001082P06AtanP3 : Rat := ((18641875728227524292369533424001075901184448889261009 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G001082P06AtanP4 : Rat := ((4942949172395898054713126239115726808555006638498669394956504316957121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G001082P06AtanP5 : Rat := ((1310637774711330892710373067551159503783519810658865212711540014041003007619043024668849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G001082P06AtanP6 : Rat := ((347519530666678489150959728790759035901821124554307193396554850216627849669452463010437837961206127698081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G001082P06AtanH6_exact : hsum (-q11EdgeS000G001082P06AtanDown ^ 2) 6 0 = q11EdgeS000G001082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge8 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (-265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082P06AtanH5_exact : hsum (-q11EdgeS000G001082P06AtanDown ^ 2) 5 1 = q11EdgeS000G001082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge8 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (-265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-265152994497827569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH6)) = q11EdgeS000G001082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P06AtanDown ^ 2) 5 0 q11EdgeS000G001082P06AtanH6 q11EdgeS000G001082P06AtanH5 q11EdgeS000G001082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_421b60875454aef1 : q11EdgeS000G001082P06AtanH4 = N3.frac (831134114608107077162375) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanH4_exact : hsum (-q11EdgeS000G001082P06AtanDown ^ 2) 4 2 = q11EdgeS000G001082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge8 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (-265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P06AtanH4 = N3.frac (831134114608107077162375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_421b60875454aef1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-265152994497827569 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-265152994497827569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH5) = N3.frac (-265152994497827569) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-265152994497827569 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831134114608107077162375 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH5)) = N3.frac (831134114608107077162375) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831134114608107077162375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831134114608107077162375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH5)) = q11EdgeS000G001082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P06AtanDown ^ 2) 4 1 q11EdgeS000G001082P06AtanH5 q11EdgeS000G001082P06AtanH4 q11EdgeS000G001082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_658adb8f7c027fe9 : q11EdgeS000G001082P06AtanH3 = N3.frac (565188543667664889417653450303374860673616048479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanH3_exact : hsum (-q11EdgeS000G001082P06AtanDown ^ 2) 3 3 = q11EdgeS000G001082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge8 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (-265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P06AtanH3 = N3.frac (565188543667664889417653450303374860673616048479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_658adb8f7c027fe9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P06AtanH4 = N3.frac (831134114608107077162375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_421b60875454aef1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-265152994497827569 : Int) * (831134114608107077162375 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-220377699317640203970514089316190564516375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH4) = N3.frac (-220377699317640203970514089316190564516375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-220377699317640203970514089316190564516375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565188543667664889417653450303374860673616048479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH4)) = N3.frac (565188543667664889417653450303374860673616048479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565188543667664889417653450303374860673616048479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565188543667664889417653450303374860673616048479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH4)) = q11EdgeS000G001082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P06AtanDown ^ 2) 3 2 q11EdgeS000G001082P06AtanH4 q11EdgeS000G001082P06AtanH3 q11EdgeS000G001082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd6b733971f1d8a6 : q11EdgeS000G001082P06AtanH2 = N3.frac (42704448476884606757948881545207232262544478955610377155799561715674179) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanH2_exact : hsum (-q11EdgeS000G001082P06AtanDown ^ 2) 2 4 = q11EdgeS000G001082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge8 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (-265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P06AtanH2 = N3.frac (42704448476884606757948881545207232262544478955610377155799561715674179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cd6b733971f1d8a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P06AtanH3 = N3.frac (565188543667664889417653450303374860673616048479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_658adb8f7c027fe9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-265152994497827569 : Int) * (565188543667664889417653450303374860673616048479 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-21408776401335360734070526372544899351561938777930853711383816793 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH3) = N3.frac (-21408776401335360734070526372544899351561938777930853711383816793) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-21408776401335360734070526372544899351561938777930853711383816793 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42704448476884606757948881545207232262544478955610377155799561715674179 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH3)) = N3.frac (42704448476884606757948881545207232262544478955610377155799561715674179) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42704448476884606757948881545207232262544478955610377155799561715674179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42704448476884606757948881545207232262544478955610377155799561715674179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH3)) = q11EdgeS000G001082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P06AtanDown ^ 2) 2 3 q11EdgeS000G001082P06AtanH3 q11EdgeS000G001082P06AtanH2 q11EdgeS000G001082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad0a192ca4388a61 : q11EdgeS000G001082P06AtanH1 = N3.frac (5377763654310651243603651501405041851468765772735379970707097613664343187759858382852441431789) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanH1_exact : hsum (-q11EdgeS000G001082P06AtanDown ^ 2) 1 5 = q11EdgeS000G001082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge8 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (-265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P06AtanH1 = N3.frac (5377763654310651243603651501405041851468765772735379970707097613664343187759858382852441431789) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad0a192ca4388a61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P06AtanH2 = N3.frac (42704448476884606757948881545207232262544478955610377155799561715674179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cd6b733971f1d8a6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-265152994497827569 : Int) * (42704448476884606757948881545207232262544478955610377155799561715674179 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-11323212392024145045115995716493707110786542691730972313172631223443615350521471727640851 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH2) = N3.frac (-11323212392024145045115995716493707110786542691730972313172631223443615350521471727640851) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-11323212392024145045115995716493707110786542691730972313172631223443615350521471727640851 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5377763654310651243603651501405041851468765772735379970707097613664343187759858382852441431789 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH2)) = N3.frac (5377763654310651243603651501405041851468765772735379970707097613664343187759858382852441431789) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5377763654310651243603651501405041851468765772735379970707097613664343187759858382852441431789 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5377763654310651243603651501405041851468765772735379970707097613664343187759858382852441431789 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH2)) = q11EdgeS000G001082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P06AtanDown ^ 2) 1 4 q11EdgeS000G001082P06AtanH2 q11EdgeS000G001082P06AtanH1 q11EdgeS000G001082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5fc24435dd129e0e : q11EdgeS000G001082P06AtanH0 = N3.frac (1218998140770817558580692789738768711919974353761413370825337295313931595544171619038874488736541709435125085052926179) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanH0_exact : hsum (-q11EdgeS000G001082P06AtanDown ^ 2) 0 6 = q11EdgeS000G001082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge8 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (-265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P06AtanH0 = N3.frac (1218998140770817558580692789738768711919974353761413370825337295313931595544171619038874488736541709435125085052926179) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5fc24435dd129e0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P06AtanH1 = N3.frac (5377763654310651243603651501405041851468765772735379970707097613664343187759858382852441431789) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad0a192ca4388a61
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-265152994497827569 : Int) * (5377763654310651243603651501405041851468765772735379970707097613664343187759858382852441431789 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-1425930136642049190013359424340174680079918611385464313031879920421761523334251754373523960368202329968397190941 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH1) = N3.frac (-1425930136642049190013359424340174680079918611385464313031879920421761523334251754373523960368202329968397190941) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-1425930136642049190013359424340174680079918611385464313031879920421761523334251754373523960368202329968397190941 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218998140770817558580692789738768711919974353761413370825337295313931595544171619038874488736541709435125085052926179 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH1)) = N3.frac (1218998140770817558580692789738768711919974353761413370825337295313931595544171619038874488736541709435125085052926179) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218998140770817558580692789738768711919974353761413370825337295313931595544171619038874488736541709435125085052926179 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218998140770817558580692789738768711919974353761413370825337295313931595544171619038874488736541709435125085052926179 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P06AtanDown ^ 2)) * q11EdgeS000G001082P06AtanH1)) = q11EdgeS000G001082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P06AtanDown ^ 2) 0 5 q11EdgeS000G001082P06AtanH1 q11EdgeS000G001082P06AtanH0 q11EdgeS000G001082P06AtanH1_exact hBridge33
theorem q11EdgeS000G001082P06AtanP0_exact : (q11EdgeS000G001082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e60a0c26962e29d : q11EdgeS000G001082P06AtanP1 = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanP1_exact : (q11EdgeS000G001082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G001082P06AtanP1 = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3e60a0c26962e29d
  have hBridge2 : q11EdgeS000G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge10 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (265152994497827569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P06AtanP0 * (q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265152994497827569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (265152994497827569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P06AtanP0 * (q11EdgeS000G001082P06AtanDown ^ 2)) = q11EdgeS000G001082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06AtanDown ^ 2) 0 q11EdgeS000G001082P06AtanP0 q11EdgeS000G001082P06AtanP1 q11EdgeS000G001082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3466073520f3f747 : q11EdgeS000G001082P06AtanP2 = N3.frac (70306110491164977080015460456449761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanP2_exact : (q11EdgeS000G001082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G001082P06AtanP2 = N3.frac (70306110491164977080015460456449761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3466073520f3f747
  have hBridge2 : q11EdgeS000G001082P06AtanP1 = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3e60a0c26962e29d
  have hBridge3 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge10 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (265152994497827569 : Int) * (265152994497827569 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (70306110491164977080015460456449761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P06AtanP1 * (q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (70306110491164977080015460456449761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70306110491164977080015460456449761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (70306110491164977080015460456449761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P06AtanP1 * (q11EdgeS000G001082P06AtanDown ^ 2)) = q11EdgeS000G001082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06AtanDown ^ 2) 1 q11EdgeS000G001082P06AtanP1 q11EdgeS000G001082P06AtanP2 q11EdgeS000G001082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe1600d93d7f8401 : q11EdgeS000G001082P06AtanP3 = N3.frac (18641875728227524292369533424001075901184448889261009) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanP3_exact : (q11EdgeS000G001082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G001082P06AtanP3 = N3.frac (18641875728227524292369533424001075901184448889261009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fe1600d93d7f8401
  have hBridge2 : q11EdgeS000G001082P06AtanP2 = N3.frac (70306110491164977080015460456449761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3466073520f3f747
  have hBridge3 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge10 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70306110491164977080015460456449761 : Int) * (265152994497827569 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (18641875728227524292369533424001075901184448889261009 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P06AtanP2 * (q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (18641875728227524292369533424001075901184448889261009) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18641875728227524292369533424001075901184448889261009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (18641875728227524292369533424001075901184448889261009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P06AtanP2 * (q11EdgeS000G001082P06AtanDown ^ 2)) = q11EdgeS000G001082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06AtanDown ^ 2) 2 q11EdgeS000G001082P06AtanP2 q11EdgeS000G001082P06AtanP3 q11EdgeS000G001082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2acce93b24a2a8aa : q11EdgeS000G001082P06AtanP4 = N3.frac (4942949172395898054713126239115726808555006638498669394956504316957121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanP4_exact : (q11EdgeS000G001082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G001082P06AtanP4 = N3.frac (4942949172395898054713126239115726808555006638498669394956504316957121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2acce93b24a2a8aa
  have hBridge2 : q11EdgeS000G001082P06AtanP3 = N3.frac (18641875728227524292369533424001075901184448889261009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fe1600d93d7f8401
  have hBridge3 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge10 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18641875728227524292369533424001075901184448889261009 : Int) * (265152994497827569 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4942949172395898054713126239115726808555006638498669394956504316957121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P06AtanP3 * (q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (4942949172395898054713126239115726808555006638498669394956504316957121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4942949172395898054713126239115726808555006638498669394956504316957121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4942949172395898054713126239115726808555006638498669394956504316957121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P06AtanP3 * (q11EdgeS000G001082P06AtanDown ^ 2)) = q11EdgeS000G001082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06AtanDown ^ 2) 3 q11EdgeS000G001082P06AtanP3 q11EdgeS000G001082P06AtanP4 q11EdgeS000G001082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b6c44eb2b5ea109 : q11EdgeS000G001082P06AtanP5 = N3.frac (1310637774711330892710373067551159503783519810658865212711540014041003007619043024668849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanP5_exact : (q11EdgeS000G001082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G001082P06AtanP5 = N3.frac (1310637774711330892710373067551159503783519810658865212711540014041003007619043024668849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3b6c44eb2b5ea109
  have hBridge2 : q11EdgeS000G001082P06AtanP4 = N3.frac (4942949172395898054713126239115726808555006638498669394956504316957121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2acce93b24a2a8aa
  have hBridge3 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge10 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4942949172395898054713126239115726808555006638498669394956504316957121 : Int) * (265152994497827569 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1310637774711330892710373067551159503783519810658865212711540014041003007619043024668849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P06AtanP4 * (q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (1310637774711330892710373067551159503783519810658865212711540014041003007619043024668849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1310637774711330892710373067551159503783519810658865212711540014041003007619043024668849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1310637774711330892710373067551159503783519810658865212711540014041003007619043024668849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P06AtanP4 * (q11EdgeS000G001082P06AtanDown ^ 2)) = q11EdgeS000G001082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06AtanDown ^ 2) 4 q11EdgeS000G001082P06AtanP4 q11EdgeS000G001082P06AtanP5 q11EdgeS000G001082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e50e80c8476b6e43 : q11EdgeS000G001082P06AtanP6 = N3.frac (347519530666678489150959728790759035901821124554307193396554850216627849669452463010437837961206127698081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanP6_exact : (q11EdgeS000G001082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G001082P06AtanP6 = N3.frac (347519530666678489150959728790759035901821124554307193396554850216627849669452463010437837961206127698081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e50e80c8476b6e43
  have hBridge2 : q11EdgeS000G001082P06AtanP5 = N3.frac (1310637774711330892710373067551159503783519810658865212711540014041003007619043024668849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3b6c44eb2b5ea109
  have hBridge3 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (514930087 : Int) * (514930087 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (265152994497827569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P06AtanDown ^ 2) = (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanDown) := pow_two q11EdgeS000G001082P06AtanDown
  have hBridge10 : (q11EdgeS000G001082P06AtanDown ^ 2) = N3.frac (265152994497827569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1310637774711330892710373067551159503783519810658865212711540014041003007619043024668849 : Int) * (265152994497827569 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (347519530666678489150959728790759035901821124554307193396554850216627849669452463010437837961206127698081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P06AtanP5 * (q11EdgeS000G001082P06AtanDown ^ 2)) = N3.frac (347519530666678489150959728790759035901821124554307193396554850216627849669452463010437837961206127698081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347519530666678489150959728790759035901821124554307193396554850216627849669452463010437837961206127698081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (347519530666678489150959728790759035901821124554307193396554850216627849669452463010437837961206127698081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P06AtanP5 * (q11EdgeS000G001082P06AtanDown ^ 2)) = q11EdgeS000G001082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P06AtanDown ^ 2) 5 q11EdgeS000G001082P06AtanP5 q11EdgeS000G001082P06AtanP6 q11EdgeS000G001082P06AtanP5_exact hBridge19
def q11EdgeS000G001082P06AtanSeries : QI := ⟨((616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Rat) / (6435 * 2 ^ 494)), ((616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G001082P06AtanShifted : QI := ⟨((616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Rat) / (6435 * 2 ^ 494)), ((616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G001082P06AtanPositive : QI := ⟨((9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259 : Rat) / (122737884521484375 * 2 ^ 494)), ((9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS000G001082P06AtanValue : QI := ⟨((1725049108239 : Rat) / 1099511627776), ((1725049108241 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8faf060326c54b2c : q11EdgeS000G001082P06AtanSeries.lo = N3.frac (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8298bb4f7ecd7d2 : q11EdgeS000G001082P06AtanSeries.hi = N3.frac (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanSeries_exact : atser q11EdgeS000G001082P06AtanRatio = q11EdgeS000G001082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082P06AtanRatio q11EdgeS000G001082P06AtanDown q11EdgeS000G001082P06AtanUp q11EdgeS000G001082P06AtanH0 q11EdgeS000G001082P06AtanP6 q11EdgeS000G001082P06AtanSeries
    q11EdgeS000G001082P06AtanDown_exact q11EdgeS000G001082P06AtanUp_exact q11EdgeS000G001082P06AtanH0_exact q11EdgeS000G001082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P06AtanDown = N3.frac (514930087) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G001082P06AtanUp = N3.frac (2059720349) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P06AtanH0 = N3.frac (1218998140770817558580692789738768711919974353761413370825337295313931595544171619038874488736541709435125085052926179) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5fc24435dd129e0e
  have hBridge7 : q11EdgeS000G001082P06AtanP6 = N3.frac (347519530666678489150959728790759035901821124554307193396554850216627849669452463010437837961206127698081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e50e80c8476b6e43
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (514930087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514930087 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (514930087 : Int) * (1218998140770817558580692789738768711919974353761413370825337295313931595544171619038874488736541709435125085052926179 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (627698818679955332501083734740456880101830331020133364282054195280347488805609104134618496867187942518557680902185676957047573 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanH0) = N3.frac (627698818679955332501083734740456880101830331020133364282054195280347488805609104134618496867187942518557680902185676957047573) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (514930087 : Int) * (347519530666678489150959728790759035901821124554307193396554850216627849669452463010437837961206127698081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (178948262160391922419532249279721955152960875125187239320413814522320147476914078020329037809455773960505959063047 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanP6) = N3.frac (178948262160391922419532249279721955152960875125187239320413814522320147476914078020329037809455773960505959063047) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (178948262160391922419532249279721955152960875125187239320413814522320147476914078020329037809455773960505959063047 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (178948262160391922419532249279721955152960875125187239320413814522320147476914078020329037809455773960505959063047 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanP6) / (13 : Rat)) = N3.frac (178948262160391922419532249279721955152960875125187239320413814522320147476914078020329037809455773960505959063047) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((627698818679955332501083734740456880101830331020133364282054195280347488805609104134618496867187942518557680902185676957047573 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (178948262160391922419532249279721955152960875125187239320413814522320147476914078020329037809455773960505959063047 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanH0) - ((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanP6) / (13 : Rat))) = N3.frac (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((627698818679955332501083734740456880101830331020133364282054195280347488805609104134618496867187942518557680902185676957047573 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (178948262160391922419532249279721955152960875125187239320413814522320147476914078020329037809455773960505959063047 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (616558563435587098719731430430697354210088955961882247532634454279415258529582415693782531352174331710838320448750614676189243613897601542492953448329 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanH0) + ((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanP6) / (13 : Rat))) = N3.frac (616558563435587098719731430430697354210088955961882247532634454279415258529582415693782531352174331710838320448750614676189243613897601542492953448329) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2059720349 : Int) * 274877906944 - (514930087 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G001082P06AtanUp - q11EdgeS000G001082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((616558563435587098719731430430697354210088955961882247532634454279415258529582415693782531352174331710838320448750614676189243613897601542492953448329 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanH0) + ((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P06AtanUp - q11EdgeS000G001082P06AtanDown)) = N3.frac (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082P06AtanSeries.lo = N3.frac (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8faf060326c54b2c
  have hBridge52 : q11EdgeS000G001082P06AtanSeries.hi = N3.frac (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8298bb4f7ecd7d2
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanH0) - ((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanP6) / (13 : Rat))) = q11EdgeS000G001082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanH0) + ((q11EdgeS000G001082P06AtanDown * q11EdgeS000G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P06AtanUp - q11EdgeS000G001082P06AtanDown)) = q11EdgeS000G001082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_03f446420ef97670 : q11EdgeS000G001082P06AtanShifted.lo = N3.frac (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b938e359591671fb : q11EdgeS000G001082P06AtanShifted.hi = N3.frac (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanShifted_exact : atanS q11EdgeS000G001082P06AtanReduced = q11EdgeS000G001082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082P06AtanReduced q11EdgeS000G001082P06AtanRatio q11EdgeS000G001082P06AtanIndex q11EdgeS000G001082P06AtanSeries q11EdgeS000G001082P06AtanShifted
    q11EdgeS000G001082P06AtanIndex_exact q11EdgeS000G001082P06AtanRatio_exact q11EdgeS000G001082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P06AtanSeries.lo = N3.frac (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8faf060326c54b2c
  have hBridge5 : q11EdgeS000G001082P06AtanSeries.hi = N3.frac (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8298bb4f7ecd7d2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082P06AtanSeries.lo) = N3.frac (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082P06AtanSeries.hi) = N3.frac (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082P06AtanShifted.lo = N3.frac (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03f446420ef97670
  have hBridge17 : q11EdgeS000G001082P06AtanShifted.hi = N3.frac (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b938e359591671fb
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082P06AtanSeries.lo) = q11EdgeS000G001082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082P06AtanSeries.hi) = q11EdgeS000G001082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2e3ca2eb4885b18f : q11EdgeS000G001082P06AtanPositive.lo = N3.frac (9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c9915924a9a2796 : q11EdgeS000G001082P06AtanPositive.hi = N3.frac (9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P06AtanPositive_exact : atanP q11EdgeS000G001082P06AtanMagnitude = q11EdgeS000G001082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082P06AtanMagnitude q11EdgeS000G001082P06AtanReduced q11EdgeS000G001082P06AtanShifted q11EdgeS000G001082P06AtanPositive
    q11EdgeS000G001082P06AtanReduced_exact q11EdgeS000G001082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P06AtanMagnitude = N3.frac (1757998096968168459201) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (1757998096968168459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1754704830793168459200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082P06AtanShifted.lo = N3.frac (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03f446420ef97670
  have hBridge24 : q11EdgeS000G001082P06AtanShifted.hi = N3.frac (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b938e359591671fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (616558563734928358933634172234530871250684743390085905518099524225744182160136900110404332094832854036794707289295051574513906334044491877221613375369 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P06AtanShifted.hi) = N3.frac (9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (616558563435587098719731430430697177051309417173879052195707667354679657098316041758415604142497954613892318303813374550441812252681380641593481031799 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P06AtanShifted.lo) = N3.frac (9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082P06AtanPositive.lo = N3.frac (9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2e3ca2eb4885b18f
  have hBridge46 : q11EdgeS000G001082P06AtanPositive.hi = N3.frac (9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c9915924a9a2796
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P06AtanShifted.hi) = q11EdgeS000G001082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P06AtanShifted.lo) = q11EdgeS000G001082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082P06AtanValue_exact : atanI q11EdgeS000G001082P06AtanArgument = q11EdgeS000G001082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082P06AtanArgument q11EdgeS000G001082P06AtanMagnitude q11EdgeS000G001082P06AtanPositive q11EdgeS000G001082P06AtanValue
    q11EdgeS000G001082P06AtanMagnitude_exact q11EdgeS000G001082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P06AtanArgument = N3.frac (1757998096968168459201) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (1757998096968168459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757998096968168459201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P06AtanPositive.lo = N3.frac (9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2e3ca2eb4885b18f
  have hBridge10 : q11EdgeS000G001082P06AtanPositive.hi = N3.frac (9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c9915924a9a2796
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1725049108239 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1163981752310386807531308270755113425520655115672449991920994938909497278672444781424791187947361773440511496939160534385710536142874649867866670687340711185150377984 rfl
  have hInt13 : (9849135856460321008943124250407428176870261829847970481140516258983656259444750853727400232051968080497566471402684567698279019958618241621342830870576591552787559259 : Int) * 1099511627776 < ((1725049108239 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5113659473090678820262622408532081942445666461842890431759841009587148702360427645285886866181879112313702972362793096343104377449694136365251230112659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS000G001082P06AtanPositive.lo) = N3.frac (1725049108239) 1099511627776 := root129_rdn_cert (1725049108239 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1725049108241 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1163981786822084419203556920347542044185887818876604464653646653297775821125291616150373442051531239824715149855217309098098831988068447998524367329460923726810841087 rfl
  have hInt17 : (9849135856466030490408646038493277378876254480646906741284989435186187042622836370032078071178635412361933887342151757482886428328103227808503372196191145994207055013 : Int) * 1099511627776 ≤ (1725049108241 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5113659438578981208590373758939653323780433758638735959027189295198870159907580810560304612077709645929499319446736321630716081604500338234593533470539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS000G001082P06AtanPositive.hi) = N3.frac (1725049108241) 1099511627776 := root129_rup_cert (1725049108241 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082P06AtanValue.lo = N3.frac (1725049108239) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082P06AtanValue.hi = N3.frac (1725049108241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725049108239 : Int) * 1099511627776 = (1725049108239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082P06AtanPositive.lo) = q11EdgeS000G001082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725049108241 : Int) * 1099511627776 = (1725049108241 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082P06AtanPositive.hi) = q11EdgeS000G001082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082P06 : EV := ⟨⟨((-1014449039875 : Rat) / 1099511627776), ((-1981345781 : Rat) / 2147483648)⟩, ⟨((749938610527 : Rat) / 2199023255552), ((749938610529 : Rat) / 2199023255552)⟩, ⟨((1725049108239 : Rat) / 1099511627776), ((1725049108241 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082P06AtU_exact : edge q11EdgeS000G001082P06U q11EdgeS000G001082Y = q11EdgeS000G001082P06 := by
  refine q11Edge082_exact q11EdgeS000G001082P06U q11EdgeS000G001082Y q11EdgeS000G001082P06LogArgument q11EdgeS000G001082P06AtanArgument q11EdgeS000G001082P06LogValue q11EdgeS000G001082P06AtanValue q11EdgeS000G001082P06
    q11EdgeS000G001082P06LogArgument_exact q11EdgeS000G001082P06AtanArgument_exact q11EdgeS000G001082P06LogValue_exact q11EdgeS000G001082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P06U = N3.frac (1757998096968168459201) (1250001654522545245000) := rfl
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
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (1757998096968168459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757998096968168459201 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082P06LogValue.lo = N3.frac (749938610527) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082P06LogValue.hi = N3.frac (749938610529) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749938610527 : Int) * (2199023255552 : Int) = (749938610527 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.lo) = N3.frac (749938610527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749938610529 : Int) * (2199023255552 : Int) = (749938610529 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.hi) = N3.frac (749938610529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082P06AtanValue.lo = N3.frac (1725049108239) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082P06AtanValue.hi = N3.frac (1725049108241) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749938610527 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449084645025 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449084645025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109951308310942153153644698009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1757998096968168459201 : Int) * (-1449084645025 : Int) * (109951308310942153153644698009600 : Int) = (-101899521931989756817027291205001 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.lo) - (1 : Rat))) = N3.frac (-101899521931989756817027291205001) (109951308310942153153644698009600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1725049108239 : Int) * (4294972980896177857564246016 : Int) = (17753268369929414111953125 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082P06AtanValue.lo) = N3.frac (17753268369929414111953125) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109951308310942153153644698009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109951308310942153153644698009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101899521931989756817027291205001 : Int) * 4294972980896177857564246016 + (17753268369929414111953125 : Int) * 109951308310942153153644698009600) * (109951308310942153153644698009600 : Int) = (-101445038261719563815761291205001 : Int) * 109951308310942153153644698009600 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P06AtanValue.lo)) = N3.frac (-101445038261719563815761291205001) (109951308310942153153644698009600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749938610529 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449084645023 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449084645023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1757998096968168459201 : Int) * (-1449084645023 : Int) * (2748782707773553828841117450240000 : Int) = (-2547488048296227924231745943206623 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2547488048296227924231745943206623) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1725049108241 : Int) * (4294972980896177857564246016 : Int) = (17753268369949997025546875 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082P06AtanValue.hi) = N3.frac (17753268369949997025546875) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2547488048296227924231745943206623 : Int) * 4294972980896177857564246016 + (17753268369949997025546875 : Int) * 2748782707773553828841117450240000) * (2748782707773553828841117450240000 : Int) = (-2536125956539459926135395943206623 : Int) * 2748782707773553828841117450240000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P06AtanValue.hi)) = N3.frac (-2536125956539459926135395943206623) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109951308310942153153644698009600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1014449039875 : Int) * 109951308310942153153644698009600 ≤ (-101445038261719563815761291205001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93496103487660195260841511092224 rfl
  have hInt80 : (-101445038261719563815761291205001 : Int) * 1099511627776 < ((-1014449039875 : Int)+1) * 109951308310942153153644698009600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16455204823281957892803186917375 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P06AtanValue.lo))) = N3.frac (-1014449039875) 1099511627776 := root129_rdn_cert (-1014449039875 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748782707773553828841117450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1014449039872 : Int)-1) * 2748782707773553828841117450240000 < (-2536125956539459926135395943206623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 720199807904655175012949585559551 rfl
  have hInt84 : (-2536125956539459926135395943206623 : Int) * 1099511627776 ≤ (-1014449039872 : Int) * 2748782707773553828841117450240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028582899868898653828167864680448 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P06AtanValue.hi))) = N3.frac (-1014449039872) 1099511627776 := root129_rup_cert (-1014449039872 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082P06.g.lo = N3.frac (-1014449039875) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1014449039875 : Int) * 1099511627776 = (-1014449039875 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P06AtanValue.lo))) = q11EdgeS000G001082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082P06.g.hi = N3.frac (-1981345781) (2147483648) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1014449039872 : Int) * 2147483648 = (-1981345781 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P06AtanValue.hi))) = q11EdgeS000G001082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082P06.l.lo = N3.frac (749938610527) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749938610527 : Int) * 2199023255552 = (749938610527 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.lo) = q11EdgeS000G001082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082P06.l.hi = N3.frac (749938610529) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749938610529 : Int) * 2199023255552 = (749938610529 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P06LogValue.hi) = q11EdgeS000G001082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082P06.a.lo = N3.frac (1725049108239) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725049108239 : Int) * 1099511627776 = (1725049108239 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082P06AtanValue.lo = q11EdgeS000G001082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082P06.a.hi = N3.frac (1725049108241) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725049108241 : Int) * 1099511627776 = (1725049108241 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082P06AtanValue.hi = q11EdgeS000G001082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082P06_exact : edge (q11EdgeS000G001082X - pinnedEdge 6) q11EdgeS000G001082Y = q11EdgeS000G001082P06 := by
  rw [q11EdgeS000G001082P06U_exact]
  exact q11EdgeS000G001082P06AtU_exact

end Li2Lean.P0.Q11Data
end
