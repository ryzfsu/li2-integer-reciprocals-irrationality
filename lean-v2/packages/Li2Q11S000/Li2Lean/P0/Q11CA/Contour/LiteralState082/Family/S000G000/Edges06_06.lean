/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G000.Coordinates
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
def q11EdgeS000G000082P06U : Rat := ((281279966168381807649 : Rat) / 200000029413683005000)
def q11EdgeS000G000082P06LogArgument : Rat := ((79118450217345023593510953015144834907201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082P06AtanArgument : Rat := ((281279966168381807649 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082P06U_exact : q11EdgeS000G000082X - pinnedEdge 6 = q11EdgeS000G000082P06U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 32 - (32 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (281279966168381807649 : Int) * 200000029413683005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G000082X - pinnedEdge 6) = N3.frac (281279966168381807649) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082P06U = N3.frac (281279966168381807649) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (281279966168381807649 : Int) * 200000029413683005000 = (281279966168381807649 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X - pinnedEdge 6) = q11EdgeS000G000082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082P06LogArgument_exact : q11EdgeS000G000082P06U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082P06LogArgument := by
  have hBridge1 : q11EdgeS000G000082P06U = N3.frac (281279966168381807649) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281279966168381807649 : Int) * (281279966168381807649 : Int) * (40000011765474067164747918625830025000000 : Int) = (79118419367686014289410953015144834907201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082P06U * q11EdgeS000G000082P06U) = N3.frac (79118419367686014289410953015144834907201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06U ^ 2) = (q11EdgeS000G000082P06U * q11EdgeS000G000082P06U) := pow_two q11EdgeS000G000082P06U
  have hBridge8 : (q11EdgeS000G000082P06U ^ 2) = N3.frac (79118419367686014289410953015144834907201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt10 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35128142000000 : Int) * (35128142000000 : Int) * (1600000470618962686589916745033201 : Int) = (1233986360372164000000000000 : Int) * 40000005882736601 * 40000005882736601 := rfl
  have hBridge14 : (q11EdgeS000G000082Y * q11EdgeS000G000082Y) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G000082Y ^ 2) = (q11EdgeS000G000082Y * q11EdgeS000G000082Y) := pow_two q11EdgeS000G000082Y
  have hBridge16 : (q11EdgeS000G000082Y ^ 2) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := hBridge15.trans hBridge14
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((79118419367686014289410953015144834907201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (79118450217345023593510953015144834907201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082P06U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (79118450217345023593510953015144834907201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082P06LogArgument = N3.frac (79118450217345023593510953015144834907201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79118450217345023593510953015144834907201 : Int) * 40000011765474067164747918625830025000000 = (79118450217345023593510953015144834907201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082P06U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082P06AtanArgument_exact : q11EdgeS000G000082P06U / q11EdgeS000G000082Y = q11EdgeS000G000082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G000082P06U = N3.frac (281279966168381807649) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (281279966168381807649 : Int) * 40000005882736601 * (175640710000000000 : Int) = (281279966168381807649 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082P06U / q11EdgeS000G000082Y) = N3.frac (281279966168381807649) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082P06AtanArgument = N3.frac (281279966168381807649) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281279966168381807649 : Int) * 175640710000000000 = (281279966168381807649 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082P06U / q11EdgeS000G000082Y) = q11EdgeS000G000082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082P06LogK : Int := 1
def q11EdgeS000G000082P06LogDown : Rat := ((135924422497 : Rat) / 137438953472)
def q11EdgeS000G000082P06LogUp : Rat := ((1087395379977 : Rat) / 1099511627776)
def q11EdgeS000G000082P06LogY : Rat := ((-1514530975 : Rat) / 273363375969)
theorem q11EdgeS000G000082P06LogK_exact : logRed q11EdgeS000G000082P06LogArgument = q11EdgeS000G000082P06LogK := by
  have hBridge1 : q11EdgeS000G000082P06LogArgument = N3.frac (79118450217345023593510953015144834907201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5845723746826353204320958017088246067199 : Int) * 79118450217345023593510953015144834907201 + (11562611680200614456424638358684580966815 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082P06LogArgument.num = (79118450217345023593510953015144834907201 : Int) ∧ q11EdgeS000G000082P06LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (-5845723746826353204320958017088246067199) (11562611680200614456424638358684580966815) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79118450217345023593510953015144834907201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79118450217345023593510953015144834907201 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79118450217345023593510953015144834907201 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40000011765474067164747918625830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40000011765474067164747918625830025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40000011765474067164747918625830025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80000023530948134329495837251660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79118450217345023593510953015144834907201 : Int) * 1 * (80000023530948134329495837251660050000000 : Int) = (79118450217345023593510953015144834907201 : Int) * 40000011765474067164747918625830025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082P06LogArgument / pow2z (1 : Int)) = N3.frac (79118450217345023593510953015144834907201) (80000023530948134329495837251660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80000023530948134329495837251660050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80000023530948134329495837251660049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (79118450217345023593510953015144834907201 : Int) * 3 ≤ (4 : Int) * 80000023530948134329495837251660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82644743471757466537450489961205695278397 rfl
  have hBridge42 : (q11EdgeS000G000082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80000023530948134329495837251660050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80000023530948134329495837251660049999999 rfl
  have hInt45 : (2 : Int) * 80000023530948134329495837251660050000000 ≤ (79118450217345023593510953015144834907201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77355303590138802121541184542114404721603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G000082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79118450217345023593510953015144834907201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G000082P06LogDown_exact : rdn (q11EdgeS000G000082P06LogArgument / pow2z q11EdgeS000G000082P06LogK) = q11EdgeS000G000082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P06LogArgument = N3.frac (79118450217345023593510953015144834907201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80000023530948134329495837251660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79118450217345023593510953015144834907201 : Int) * 1 * (80000023530948134329495837251660050000000 : Int) = (79118450217345023593510953015144834907201 : Int) * 40000011765474067164747918625830025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P06LogArgument / pow2z q11EdgeS000G000082P06LogK) = N3.frac (79118450217345023593510953015144834907201) (80000023530948134329495837251660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80000023530948134329495837251660050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087395379976 : Int) * 80000023530948134329495837251660050000000 ≤ (79118450217345023593510953015144834907201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63160155543936967787817002686198614014976 rfl
  have hInt18 : (79118450217345023593510953015144834907201 : Int) * 1099511627776 < ((1087395379976 : Int)+1) * 80000023530948134329495837251660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16839867987011166541678834565461435985023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082P06LogArgument / pow2z q11EdgeS000G000082P06LogK)) = N3.frac (1087395379976) 1099511627776 := root129_rdn_cert (1087395379976 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P06LogDown = N3.frac (135924422497) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087395379976 : Int) * 137438953472 = (135924422497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082P06LogArgument / pow2z q11EdgeS000G000082P06LogK)) = q11EdgeS000G000082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P06LogUp_exact : rup (q11EdgeS000G000082P06LogArgument / pow2z q11EdgeS000G000082P06LogK) = q11EdgeS000G000082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P06LogArgument = N3.frac (79118450217345023593510953015144834907201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80000023530948134329495837251660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79118450217345023593510953015144834907201 : Int) * 1 * (80000023530948134329495837251660050000000 : Int) = (79118450217345023593510953015144834907201 : Int) * 40000011765474067164747918625830025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P06LogArgument / pow2z q11EdgeS000G000082P06LogK) = N3.frac (79118450217345023593510953015144834907201) (80000023530948134329495837251660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80000023530948134329495837251660050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087395379977 : Int)-1) * 80000023530948134329495837251660050000000 < (79118450217345023593510953015144834907201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63160155543936967787817002686198614014975 rfl
  have hInt18 : (79118450217345023593510953015144834907201 : Int) * 1099511627776 ≤ (1087395379977 : Int) * 80000023530948134329495837251660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16839867987011166541678834565461435985024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082P06LogArgument / pow2z q11EdgeS000G000082P06LogK)) = N3.frac (1087395379977) 1099511627776 := root129_rup_cert (1087395379977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P06LogUp = N3.frac (1087395379977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087395379977 : Int) * 1099511627776 = (1087395379977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082P06LogArgument / pow2z q11EdgeS000G000082P06LogK)) = q11EdgeS000G000082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P06LogY_exact : logCoordinate q11EdgeS000G000082P06LogDown = q11EdgeS000G000082P06LogY := by
  have hBridge1 : q11EdgeS000G000082P06LogDown = N3.frac (135924422497) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((135924422497 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-1514530975 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082P06LogDown - (1 : Rat)) = N3.frac (-1514530975) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((135924422497 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (273363375969 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082P06LogDown + (1 : Rat)) = N3.frac (273363375969) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1514530975 : Int) * 137438953472 * (273363375969 : Int) = (-1514530975 : Int) * 137438953472 * (273363375969 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082P06LogDown - (1 : Rat)) / (q11EdgeS000G000082P06LogDown + (1 : Rat))) = N3.frac (-1514530975) (273363375969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082P06LogDown = ((q11EdgeS000G000082P06LogDown - (1 : Rat)) / (q11EdgeS000G000082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082P06LogDown = N3.frac (-1514530975) (273363375969) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt23 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1514530975 : Int) * 273363375969 = (-1514530975 : Int) * 273363375969 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082P06LogDown = q11EdgeS000G000082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082P06LogH0 : Rat := ((179431406482616601879202394012310716956559450883897250060129014819443354628305643907027732971142671091956813815601052 : Rat) / 179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677)
def q11EdgeS000G000082P06LogH1 : Rat := ((800387141848320952203102990641587746360554761649088620076263507332297116162499838640890346319 : Rat) / 2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957)
def q11EdgeS000G000082P06LogH2 : Rat := ((32132330322244909810925988661400774906127388496845970063911416329993312 : Rat) / 160658129032568849391251770643324161028291932127526098468369062666357185)
def q11EdgeS000G000082P06LogH3 : Rat := ((61427716434330811384091611393128382965823522231 : Rat) / 429983749208593392648786917565624802136302983117)
def q11EdgeS000G000082P06LogH4 : Rat := ((91335948085502824848244 : Rat) / 822002888532857313578571)
def q11EdgeS000G000082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P06LogP1 : Rat := ((2293804074234450625 : Rat) / 74727535321168846688961)
def q11EdgeS000G000082P06LogP2 : Rat := ((5261537130974565073608659595562890625 : Rat) / 5584204535176537566867362565787335092679259521)
def q11EdgeS000G000082P06LogP3 : Rat := ((12068935307765299625039346902592072086433373183837890625 : Rat) / 417293841643035972444809793878764054618940083448119736281478084847681)
def q11EdgeS000G000082P06LogP4 : Rat := ((27683772980624057541736068185867716642867076959359062835000439605712890625 : Rat) / 31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441)
def q11EdgeS000G000082P06LogP5 : Rat := ((63501151253137064129310041418181142431705406504092438744790830040455307130775547027587890625 : Rat) / 2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801)
def q11EdgeS000G000082P06LogP6 : Rat := ((145659199463023887579728153709914462209088583413240686036160189546128393908747722592836977644026279449462890625 : Rat) / 174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761)
theorem q11EdgeS000G000082P06LogH6_exact : hsum (q11EdgeS000G000082P06LogY ^ 2) 6 0 = q11EdgeS000G000082P06LogH6 := by
  have hBridge1 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt2 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge6 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge8 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082P06LogH5_exact : hsum (q11EdgeS000G000082P06LogY ^ 2) 5 1 = q11EdgeS000G000082P06LogH5 := by
  have hBridge1 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt2 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge6 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge8 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2293804074234450625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74727535321168846688961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH6)) = q11EdgeS000G000082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 5 0 q11EdgeS000G000082P06LogH6 q11EdgeS000G000082P06LogH5 q11EdgeS000G000082P06LogH6_exact hBridge32
theorem q11EdgeS000G000082P06LogH4_exact : hsum (q11EdgeS000G000082P06LogY ^ 2) 4 2 = q11EdgeS000G000082P06LogH4 := by
  have hBridge1 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt2 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge6 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge8 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P06LogH4 = N3.frac (91335948085502824848244) (822002888532857313578571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (822002888532857313578571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2293804074234450625 : Int) * (1 : Int) * (822002888532857313578571 : Int) = (2293804074234450625 : Int) * 74727535321168846688961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH5) = N3.frac (2293804074234450625) (822002888532857313578571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (822002888532857313578571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (822002888532857313578571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 822002888532857313578571 + (2293804074234450625 : Int) * 9) * (822002888532857313578571 : Int) = (91335948085502824848244 : Int) * 9 * 822002888532857313578571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH5)) = N3.frac (91335948085502824848244) (822002888532857313578571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (822002888532857313578571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (822002888532857313578571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91335948085502824848244 : Int) * 822002888532857313578571 = (91335948085502824848244 : Int) * 822002888532857313578571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH5)) = q11EdgeS000G000082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 4 1 q11EdgeS000G000082P06LogH5 q11EdgeS000G000082P06LogH4 q11EdgeS000G000082P06LogH5_exact hBridge32
theorem q11EdgeS000G000082P06LogH3_exact : hsum (q11EdgeS000G000082P06LogY ^ 2) 3 3 = q11EdgeS000G000082P06LogH3 := by
  have hBridge1 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt2 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge6 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge8 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P06LogH3 = N3.frac (61427716434330811384091611393128382965823522231) (429983749208593392648786917565624802136302983117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P06LogH4 = N3.frac (91335948085502824848244) (822002888532857313578571) := rfl
  have hInt19 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (822002888532857313578571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61426249886941913235540988223660686019471854731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2293804074234450625 : Int) * (91335948085502824848244 : Int) * (61426249886941913235540988223660686019471854731 : Int) = (209506769842592650089024209670992335952500 : Int) * 74727535321168846688961 * 822002888532857313578571 := rfl
  have hBridge23 : ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH4) = N3.frac (209506769842592650089024209670992335952500) (61426249886941913235540988223660686019471854731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61426249886941913235540988223660686019471854731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429983749208593392648786917565624802136302983117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61426249886941913235540988223660686019471854731 + (209506769842592650089024209670992335952500 : Int) * 7) * (429983749208593392648786917565624802136302983117 : Int) = (61427716434330811384091611393128382965823522231 : Int) * 7 * 61426249886941913235540988223660686019471854731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH4)) = N3.frac (61427716434330811384091611393128382965823522231) (429983749208593392648786917565624802136302983117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429983749208593392648786917565624802136302983117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429983749208593392648786917565624802136302983117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61427716434330811384091611393128382965823522231 : Int) * 429983749208593392648786917565624802136302983117 = (61427716434330811384091611393128382965823522231 : Int) * 429983749208593392648786917565624802136302983117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH4)) = q11EdgeS000G000082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 3 2 q11EdgeS000G000082P06LogH4 q11EdgeS000G000082P06LogH3 q11EdgeS000G000082P06LogH4_exact hBridge32
theorem q11EdgeS000G000082P06LogH2_exact : hsum (q11EdgeS000G000082P06LogY ^ 2) 2 4 = q11EdgeS000G000082P06LogH2 := by
  have hBridge1 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt2 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge6 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge8 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P06LogH2 = N3.frac (32132330322244909810925988661400774906127388496845970063911416329993312) (160658129032568849391251770643324161028291932127526098468369062666357185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P06LogH3 = N3.frac (61427716434330811384091611393128382965823522231) (429983749208593392648786917565624802136302983117) := rfl
  have hInt19 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429983749208593392648786917565624802136302983117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32131625806513769878250354128664832205658386425505219693673812533271437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2293804074234450625 : Int) * (61427716434330811384091611393128382965823522231 : Int) * (32131625806513769878250354128664832205658386425505219693673812533271437 : Int) = (140903146227986535126906547188540093800414268150074047520759344375 : Int) * 74727535321168846688961 * 429983749208593392648786917565624802136302983117 := rfl
  have hBridge23 : ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH3) = N3.frac (140903146227986535126906547188540093800414268150074047520759344375) (32131625806513769878250354128664832205658386425505219693673812533271437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32131625806513769878250354128664832205658386425505219693673812533271437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160658129032568849391251770643324161028291932127526098468369062666357185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32131625806513769878250354128664832205658386425505219693673812533271437 + (140903146227986535126906547188540093800414268150074047520759344375 : Int) * 5) * (160658129032568849391251770643324161028291932127526098468369062666357185 : Int) = (32132330322244909810925988661400774906127388496845970063911416329993312 : Int) * 5 * 32131625806513769878250354128664832205658386425505219693673812533271437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH3)) = N3.frac (32132330322244909810925988661400774906127388496845970063911416329993312) (160658129032568849391251770643324161028291932127526098468369062666357185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160658129032568849391251770643324161028291932127526098468369062666357185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160658129032568849391251770643324161028291932127526098468369062666357185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32132330322244909810925988661400774906127388496845970063911416329993312 : Int) * 160658129032568849391251770643324161028291932127526098468369062666357185 = (32132330322244909810925988661400774906127388496845970063911416329993312 : Int) * 160658129032568849391251770643324161028291932127526098468369062666357185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH3)) = q11EdgeS000G000082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 2 3 q11EdgeS000G000082P06LogH3 q11EdgeS000G000082P06LogH2 q11EdgeS000G000082P06LogH3_exact hBridge32
theorem q11EdgeS000G000082P06LogH1_exact : hsum (q11EdgeS000G000082P06LogY ^ 2) 1 5 = q11EdgeS000G000082P06LogH1 := by
  have hBridge1 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt2 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge6 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge8 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P06LogH1 = N3.frac (800387141848320952203102990641587746360554761649088620076263507332297116162499838640890346319) (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P06LogH2 = N3.frac (32132330322244909810925988661400774906127388496845970063911416329993312) (160658129032568849391251770643324161028291932127526098468369062666357185) := rfl
  have hInt19 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160658129032568849391251770643324161028291932127526098468369062666357185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2293804074234450625 : Int) * (32132330322244909810925988661400774906127388496845970063911416329993312 : Int) * (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 : Int) = (14741054041562510375364274602447826779368059269854380969157079072612821792311045248844000 : Int) * 74727535321168846688961 * 160658129032568849391251770643324161028291932127526098468369062666357185 := rfl
  have hBridge23 : ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH2) = N3.frac (14741054041562510375364274602447826779368059269854380969157079072612821792311045248844000) (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 + (14741054041562510375364274602447826779368059269854380969157079072612821792311045248844000 : Int) * 3) * (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 : Int) = (800387141848320952203102990641587746360554761649088620076263507332297116162499838640890346319 : Int) * 3 * 2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH2)) = N3.frac (800387141848320952203102990641587746360554761649088620076263507332297116162499838640890346319) (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (800387141848320952203102990641587746360554761649088620076263507332297116162499838640890346319 : Int) * 2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 = (800387141848320952203102990641587746360554761649088620076263507332297116162499838640890346319 : Int) * 2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH2)) = q11EdgeS000G000082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 1 4 q11EdgeS000G000082P06LogH2 q11EdgeS000G000082P06LogH1 q11EdgeS000G000082P06LogH2_exact hBridge32
theorem q11EdgeS000G000082P06LogH0_exact : hsum (q11EdgeS000G000082P06LogY ^ 2) 0 6 = q11EdgeS000G000082P06LogH0 := by
  have hBridge1 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt2 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge6 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge8 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P06LogH0 = N3.frac (179431406482616601879202394012310716956559450883897250060129014819443354628305643907027732971142671091956813815601052) (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P06LogH1 = N3.frac (800387141848320952203102990641587746360554761649088620076263507332297116162499838640890346319) (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957) := rfl
  have hInt19 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2293804074234450625 : Int) * (800387141848320952203102990641587746360554761649088620076263507332297116162499838640890346319 : Int) * (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 : Int) = (1835931286936545755871339417819870469525608583297351974333326281473619523790742517468812588105548995856955999375 : Int) * 74727535321168846688961 * 2401117202382838169078182879100955895601326180769456297085883050759673510022122582786924506957 := rfl
  have hBridge23 : ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH1) = N3.frac (1835931286936545755871339417819870469525608583297351974333326281473619523790742517468812588105548995856955999375) (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 + (1835931286936545755871339417819870469525608583297351974333326281473619523790742517468812588105548995856955999375 : Int) * 1) * (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 : Int) = (179431406482616601879202394012310716956559450883897250060129014819443354628305643907027732971142671091956813815601052 : Int) * 1 * 179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH1)) = N3.frac (179431406482616601879202394012310716956559450883897250060129014819443354628305643907027732971142671091956813815601052) (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179431406482616601879202394012310716956559450883897250060129014819443354628305643907027732971142671091956813815601052 : Int) * 179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 = (179431406482616601879202394012310716956559450883897250060129014819443354628305643907027732971142671091956813815601052 : Int) * 179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P06LogY ^ 2) * q11EdgeS000G000082P06LogH1)) = q11EdgeS000G000082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 0 5 q11EdgeS000G000082P06LogH1 q11EdgeS000G000082P06LogH0 q11EdgeS000G000082P06LogH1_exact hBridge32
theorem q11EdgeS000G000082P06LogP0_exact : (q11EdgeS000G000082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P06LogP0 := by
  have hBridge1 : q11EdgeS000G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082P06LogP1_exact : (q11EdgeS000G000082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P06LogP1 := by
  have hBridge1 : q11EdgeS000G000082P06LogP1 = N3.frac (2293804074234450625) (74727535321168846688961) := rfl
  have hBridge2 : q11EdgeS000G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt4 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge8 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge10 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2293804074234450625 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 1 * 74727535321168846688961 := rfl
  have hBridge15 : (q11EdgeS000G000082P06LogP0 * (q11EdgeS000G000082P06LogY ^ 2)) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2293804074234450625 : Int) * 74727535321168846688961 = (2293804074234450625 : Int) * 74727535321168846688961 := rfl
  have hBridge19 : (q11EdgeS000G000082P06LogP0 * (q11EdgeS000G000082P06LogY ^ 2)) = q11EdgeS000G000082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 0 q11EdgeS000G000082P06LogP0 q11EdgeS000G000082P06LogP1 q11EdgeS000G000082P06LogP0_exact hBridge19
theorem q11EdgeS000G000082P06LogP2_exact : (q11EdgeS000G000082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P06LogP2 := by
  have hBridge1 : q11EdgeS000G000082P06LogP2 = N3.frac (5261537130974565073608659595562890625) (5584204535176537566867362565787335092679259521) := rfl
  have hBridge2 : q11EdgeS000G000082P06LogP1 = N3.frac (2293804074234450625) (74727535321168846688961) := rfl
  have hBridge3 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt4 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge8 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge10 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge9.trans hBridge8
  have hInt11 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5584204535176537566867362565787335092679259521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2293804074234450625 : Int) * (2293804074234450625 : Int) * (5584204535176537566867362565787335092679259521 : Int) = (5261537130974565073608659595562890625 : Int) * 74727535321168846688961 * 74727535321168846688961 := rfl
  have hBridge15 : (q11EdgeS000G000082P06LogP1 * (q11EdgeS000G000082P06LogY ^ 2)) = N3.frac (5261537130974565073608659595562890625) (5584204535176537566867362565787335092679259521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5584204535176537566867362565787335092679259521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5584204535176537566867362565787335092679259521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5261537130974565073608659595562890625 : Int) * 5584204535176537566867362565787335092679259521 = (5261537130974565073608659595562890625 : Int) * 5584204535176537566867362565787335092679259521 := rfl
  have hBridge19 : (q11EdgeS000G000082P06LogP1 * (q11EdgeS000G000082P06LogY ^ 2)) = q11EdgeS000G000082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 1 q11EdgeS000G000082P06LogP1 q11EdgeS000G000082P06LogP2 q11EdgeS000G000082P06LogP1_exact hBridge19
theorem q11EdgeS000G000082P06LogP3_exact : (q11EdgeS000G000082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P06LogP3 := by
  have hBridge1 : q11EdgeS000G000082P06LogP3 = N3.frac (12068935307765299625039346902592072086433373183837890625) (417293841643035972444809793878764054618940083448119736281478084847681) := rfl
  have hBridge2 : q11EdgeS000G000082P06LogP2 = N3.frac (5261537130974565073608659595562890625) (5584204535176537566867362565787335092679259521) := rfl
  have hBridge3 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt4 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge8 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge10 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge9.trans hBridge8
  have hInt11 : (5584204535176537566867362565787335092679259521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (417293841643035972444809793878764054618940083448119736281478084847681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5261537130974565073608659595562890625 : Int) * (2293804074234450625 : Int) * (417293841643035972444809793878764054618940083448119736281478084847681 : Int) = (12068935307765299625039346902592072086433373183837890625 : Int) * 5584204535176537566867362565787335092679259521 * 74727535321168846688961 := rfl
  have hBridge15 : (q11EdgeS000G000082P06LogP2 * (q11EdgeS000G000082P06LogY ^ 2)) = N3.frac (12068935307765299625039346902592072086433373183837890625) (417293841643035972444809793878764054618940083448119736281478084847681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (417293841643035972444809793878764054618940083448119736281478084847681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (417293841643035972444809793878764054618940083448119736281478084847681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12068935307765299625039346902592072086433373183837890625 : Int) * 417293841643035972444809793878764054618940083448119736281478084847681 = (12068935307765299625039346902592072086433373183837890625 : Int) * 417293841643035972444809793878764054618940083448119736281478084847681 := rfl
  have hBridge19 : (q11EdgeS000G000082P06LogP2 * (q11EdgeS000G000082P06LogY ^ 2)) = q11EdgeS000G000082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 2 q11EdgeS000G000082P06LogP2 q11EdgeS000G000082P06LogP3 q11EdgeS000G000082P06LogP2_exact hBridge19
theorem q11EdgeS000G000082P06LogP4_exact : (q11EdgeS000G000082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P06LogP4 := by
  have hBridge1 : q11EdgeS000G000082P06LogP4 = N3.frac (27683772980624057541736068185867716642867076959359062835000439605712890625) (31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441) := rfl
  have hBridge2 : q11EdgeS000G000082P06LogP3 = N3.frac (12068935307765299625039346902592072086433373183837890625) (417293841643035972444809793878764054618940083448119736281478084847681) := rfl
  have hBridge3 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt4 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge8 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge10 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge9.trans hBridge8
  have hInt11 : (417293841643035972444809793878764054618940083448119736281478084847681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12068935307765299625039346902592072086433373183837890625 : Int) * (2293804074234450625 : Int) * (31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441 : Int) = (27683772980624057541736068185867716642867076959359062835000439605712890625 : Int) * 417293841643035972444809793878764054618940083448119736281478084847681 * 74727535321168846688961 := rfl
  have hBridge15 : (q11EdgeS000G000082P06LogP3 * (q11EdgeS000G000082P06LogY ^ 2)) = N3.frac (27683772980624057541736068185867716642867076959359062835000439605712890625) (31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27683772980624057541736068185867716642867076959359062835000439605712890625 : Int) * 31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441 = (27683772980624057541736068185867716642867076959359062835000439605712890625 : Int) * 31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441 := rfl
  have hBridge19 : (q11EdgeS000G000082P06LogP3 * (q11EdgeS000G000082P06LogY ^ 2)) = q11EdgeS000G000082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 3 q11EdgeS000G000082P06LogP3 q11EdgeS000G000082P06LogP4 q11EdgeS000G000082P06LogP3_exact hBridge19
theorem q11EdgeS000G000082P06LogP5_exact : (q11EdgeS000G000082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P06LogP5 := by
  have hBridge1 : q11EdgeS000G000082P06LogP5 = N3.frac (63501151253137064129310041418181142431705406504092438744790830040455307130775547027587890625) (2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801) := rfl
  have hBridge2 : q11EdgeS000G000082P06LogP4 = N3.frac (27683772980624057541736068185867716642867076959359062835000439605712890625) (31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441) := rfl
  have hBridge3 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt4 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge8 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge10 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge9.trans hBridge8
  have hInt11 : (31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27683772980624057541736068185867716642867076959359062835000439605712890625 : Int) * (2293804074234450625 : Int) * (2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801 : Int) = (63501151253137064129310041418181142431705406504092438744790830040455307130775547027587890625 : Int) * 31183340290686209988028349079233193449367872477525406455660818841034720909378215360869149441 * 74727535321168846688961 := rfl
  have hBridge15 : (q11EdgeS000G000082P06LogP4 * (q11EdgeS000G000082P06LogY ^ 2)) = N3.frac (63501151253137064129310041418181142431705406504092438744790830040455307130775547027587890625) (2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63501151253137064129310041418181142431705406504092438744790830040455307130775547027587890625 : Int) * 2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801 = (63501151253137064129310041418181142431705406504092438744790830040455307130775547027587890625 : Int) * 2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801 := rfl
  have hBridge19 : (q11EdgeS000G000082P06LogP4 * (q11EdgeS000G000082P06LogY ^ 2)) = q11EdgeS000G000082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 4 q11EdgeS000G000082P06LogP4 q11EdgeS000G000082P06LogP5 q11EdgeS000G000082P06LogP4_exact hBridge19
theorem q11EdgeS000G000082P06LogP6_exact : (q11EdgeS000G000082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P06LogP6 := by
  have hBridge1 : q11EdgeS000G000082P06LogP6 = N3.frac (145659199463023887579728153709914462209088583413240686036160189546128393908747722592836977644026279449462890625) (174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761) := rfl
  have hBridge2 : q11EdgeS000G000082P06LogP5 = N3.frac (63501151253137064129310041418181142431705406504092438744790830040455307130775547027587890625) (2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801) := rfl
  have hBridge3 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hInt4 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge8 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge10 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge9.trans hBridge8
  have hInt11 : (2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63501151253137064129310041418181142431705406504092438744790830040455307130775547027587890625 : Int) * (2293804074234450625 : Int) * (174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761 : Int) = (145659199463023887579728153709914462209088583413240686036160189546128393908747722592836977644026279449462890625 : Int) * 2330254163004281367966837956790816845273895133445635749456554305105998454659504586552081352708500851207285154020801 * 74727535321168846688961 := rfl
  have hBridge15 : (q11EdgeS000G000082P06LogP5 * (q11EdgeS000G000082P06LogY ^ 2)) = N3.frac (145659199463023887579728153709914462209088583413240686036160189546128393908747722592836977644026279449462890625) (174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145659199463023887579728153709914462209088583413240686036160189546128393908747722592836977644026279449462890625 : Int) * 174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761 = (145659199463023887579728153709914462209088583413240686036160189546128393908747722592836977644026279449462890625 : Int) * 174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761 := rfl
  have hBridge19 : (q11EdgeS000G000082P06LogP5 * (q11EdgeS000G000082P06LogY ^ 2)) = q11EdgeS000G000082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06LogY ^ 2) 5 q11EdgeS000G000082P06LogP5 q11EdgeS000G000082P06LogP6 q11EdgeS000G000082P06LogP5_exact hBridge19
def q11EdgeS000G000082P06LogPositive : QI := ⟨((374969941987 : Rat) / 549755813888), ((93742485497 : Rat) / 137438953472)⟩
theorem q11EdgeS000G000082P06LogPositive_exact : logPos q11EdgeS000G000082P06LogArgument q11EdgeS000G000082P06LogK = q11EdgeS000G000082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082P06LogArgument q11EdgeS000G000082P06LogK q11EdgeS000G000082P06LogDown q11EdgeS000G000082P06LogUp q11EdgeS000G000082P06LogY q11EdgeS000G000082P06LogH0 q11EdgeS000G000082P06LogP6 q11EdgeS000G000082P06LogPositive
    q11EdgeS000G000082P06LogDown_exact q11EdgeS000G000082P06LogUp_exact q11EdgeS000G000082P06LogY_exact q11EdgeS000G000082P06LogH0_exact q11EdgeS000G000082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P06LogDown = N3.frac (135924422497) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G000082P06LogUp = N3.frac (1087395379977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P06LogY = N3.frac (-1514530975) (273363375969) := rfl
  have hBridge7 : q11EdgeS000G000082P06LogH0 = N3.frac (179431406482616601879202394012310716956559450883897250060129014819443354628305643907027732971142671091956813815601052) (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677) := rfl
  have hBridge8 : q11EdgeS000G000082P06LogP6 = N3.frac (145659199463023887579728153709914462209088583413240686036160189546128393908747722592836977644026279449462890625) (174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (135924422497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135924422496 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (273363375969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273363375968 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1514530975 : Int) * 1 < (0 : Int) * 273363375969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1514530974 rfl
  have hBridge16 : q11EdgeS000G000082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082P06LogY) = N3.frac (1514530975) (273363375969) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1514530975) (273363375969))
  have hInt18 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1514530975 : Int) * (179431406482616601879202394012310716956559450883897250060129014819443354628305643907027732971142671091956813815601052 : Int) * (49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 : Int) = (-271754423005738642595295234025799112155167017792653513933386005440280992842478509464513521768824356513005667886035731496585700 : Int) * 273363375969 * 179429570551329665333446522672892897086089925275313952708154681493161881008781853164510264158554565542960956859601677 := rfl
  have hBridge22 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0) = N3.frac (-271754423005738642595295234025799112155167017792653513933386005440280992842478509464513521768824356513005667886035731496585700) (49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-271754423005738642595295234025799112155167017792653513933386005440280992842478509464513521768824356513005667886035731496585700 : Int) * (49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 : Int) = (-543508846011477285190590468051598224310334035585307027866772010880561985684957018929027043537648713026011335772071462993171400 : Int) * 1 * 49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) = N3.frac (-543508846011477285190590468051598224310334035585307027866772010880561985684957018929027043537648713026011335772071462993171400) (49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47601899190175985807371628736359922540848821299449993639709236609438739629075315417702581888503353681207453404656880592623357147230895329991377725409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1514530975 : Int) * (145659199463023887579728153709914462209088583413240686036160189546128393908747722592836977644026279449462890625 : Int) * (47601899190175985807371628736359922540848821299449993639709236609438739629075315417702581888503353681207453404656880592623357147230895329991377725409 : Int) = (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375 : Int) * 273363375969 * 174134150273203183098824940662217661891099738313423834535264795237354503119076584035141400922677868559138907217732732113950304164971077761 := rfl
  have hBridge32 : ((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) = N3.frac (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375) (47601899190175985807371628736359922540848821299449993639709236609438739629075315417702581888503353681207453404656880592623357147230895329991377725409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (273363375969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1514530975 : Int) * (-1514530975 : Int) * (74727535321168846688961 : Int) = (2293804074234450625 : Int) * 273363375969 * 273363375969 := rfl
  have hBridge37 : (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) = N3.frac (2293804074234450625) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082P06LogY ^ 2) = (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogY) := pow_two q11EdgeS000G000082P06LogY
  have hBridge39 : (q11EdgeS000G000082P06LogY ^ 2) = N3.frac (2293804074234450625) (74727535321168846688961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 74727535321168846688961 - (2293804074234450625 : Int) * 1) * (74727535321168846688961 : Int) = (74725241517094612238336 : Int) * 1 * 74727535321168846688961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2)) = N3.frac (74725241517094612238336) (74727535321168846688961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (47601899190175985807371628736359922540848821299449993639709236609438739629075315417702581888503353681207453404656880592623357147230895329991377725409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74727535321168846688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (47600438022885582854048467624413634218212802413106869687461999754024921314621044681339335352191872612862159776672971717501305978903072918021848694784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74725241517094612238336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375 : Int) * 74727535321168846688961 * (47600438022885582854048467624413634218212802413106869687461999754024921314621044681339335352191872612862159776672971717501305978903072918021848694784 : Int) = (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375 : Int) * 47601899190175985807371628736359922540848821299449993639709236609438739629075315417702581888503353681207453404656880592623357147230895329991377725409 * (74725241517094612238336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))) = N3.frac (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375) (47600438022885582854048467624413634218212802413106869687461999754024921314621044681339335352191872612862159776672971717501305978903072918021848694784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (47600438022885582854048467624413634218212802413106869687461999754024921314621044681339335352191872612862159776672971717501305978903072918021848694784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (23800219011442791427024233812206817109106401206553434843730999877012460657310522340669667676095936306431079888336485858750652989451536459010924347392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375 : Int) * (23800219011442791427024233812206817109106401206553434843730999877012460657310522340669667676095936306431079888336485858750652989451536459010924347392 : Int) = (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375 : Int) * 1 * 47600438022885582854048467624413634218212802413106869687461999754024921314621044681339335352191872612862159776672971717501305978903072918021848694784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2)))) = N3.frac (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375) (23800219011442791427024233812206817109106401206553434843730999877012460657310522340669667676095936306431079888336485858750652989451536459010924347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G000082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G000082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G000082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087395379977 : Int) * 137438953472 - (135924422497 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G000082P06LogUp - q11EdgeS000G000082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087395379976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (135924422497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1087395379976 : Int) = (1 : Int) * 1099511627776 * (135924422497 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082P06LogUp - q11EdgeS000G000082P06LogDown) / q11EdgeS000G000082P06LogDown) = N3.frac (1) (1087395379976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23800219011442791427024233812206817109106401206553434843730999877012460657310522340669667676095936306431079888336485858750652989451536459010924347392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1832616863881094939880866003539924917401192892904614482967286990529959470612910220231564411059387095595193151401909411123800280187768307343841174749184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-543508846011477285190590468051598224310334035585307027866772010880561985684957018929027043537648713026011335772071462993171400 : Int) * 23800219011442791427024233812206817109106401206553434843730999877012460657310522340669667676095936306431079888336485858750652989451536459010924347392 - (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375 : Int) * 49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013) * (1832616863881094939880866003539924917401192892904614482967286990529959470612910220231564411059387095595193151401909411123800280187768307343841174749184 : Int) = (-20306914892442512439151461173432439501287844044040789370710728349445138653636224612692688980900215247080927916908877707986927710699821080492819317075 : Int) * 49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 * 23800219011442791427024233812206817109106401206553434843730999877012460657310522340669667676095936306431079888336485858750652989451536459010924347392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))))) = N3.frac (-20306914892442512439151461173432439501287844044040789370710728349445138653636224612692688980900215247080927916908877707986927710699821080492819317075) (1832616863881094939880866003539924917401192892904614482967286990529959470612910220231564411059387095595193151401909411123800280187768307343841174749184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1832616863881094939880866003539924917401192892904614482967286990529959470612910220231564411059387095595193151401909411123800280187768307343841174749184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (873859817448184461536820413370096644116016813709552041515010352387408957773642644992620664148038432881924224568323808252239360898861077949448192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20306914892442512439151461173432439501287844044040789370710728349445138653636224612692688980900215247080927916908877707986927710699821080492819317075 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1832616863881094939880866003539924917401192892904614482967286990529959470612910220231564411059387095595193151401909411123800280187768307343841174749184) * (873859817448184461536820413370096644116016813709552041515010352387408957773642644992620664148038432881924224568323808252239360898861077949448192000000000000000000000 : Int) = (596030377079652556104780303357353716791706759212490973676489821395540220316568503720670061796035628382554774540932209094790153465739374747712708016663835957220364689 : Int) * 1832616863881094939880866003539924917401192892904614482967286990529959470612910220231564411059387095595193151401909411123800280187768307343841174749184 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))))) + ((q11EdgeS000G000082P06LogK : Rat) * L2.lo)) = N3.frac (596030377079652556104780303357353716791706759212490973676489821395540220316568503720670061796035628382554774540932209094790153465739374747712708016663835957220364689) (873859817448184461536820413370096644116016813709552041515010352387408957773642644992620664148038432881924224568323808252239360898861077949448192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23800219011442791427024233812206817109106401206553434843730999877012460657310522340669667676095936306431079888336485858750652989451536459010924347392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-543508846011477285190590468051598224310334035585307027866772010880561985684957018929027043537648713026011335772071462993171400 : Int) * 23800219011442791427024233812206817109106401206553434843730999877012460657310522340669667676095936306431079888336485858750652989451536459010924347392 + (220605369380453044904416070873226617616131586098224244132014577129482643901799749327558915767260323940217494964599609375 : Int) * 49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013) * (610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728 : Int) = (-6768971630814170813050487046486404205566025042920238152077943078853624798169897005454148034319962695401255506821601559942945941302108951981493157775 : Int) * 49049473154579341917409887527985703831014424803178763888670773929222657580782874717314571748934457128121888671499282777333900013 * 23800219011442791427024233812206817109106401206553434843730999877012460657310522340669667676095936306431079888336485858750652989451536459010924347392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))))) = N3.frac (-6768971630814170813050487046486404205566025042920238152077943078853624798169897005454148034319962695401255506821601559942945941302108951981493157775) (610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087395379976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6768971630814170813050487046486404205566025042920238152077943078853624798169897005454148034319962695401255506821601559942945941302108951981493157775 : Int) * 1087395379976 + (1 : Int) * 610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728) * (610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728 : Int) = (-6768971630252395124823958443359797805673393355694241178654199004870833441004508384089697567686012480452138130254141309954033123125828550306909224847 : Int) * 610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728 * 1087395379976 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))))) + ((q11EdgeS000G000082P06LogUp - q11EdgeS000G000082P06LogDown) / q11EdgeS000G000082P06LogDown)) = N3.frac (-6768971630252395124823958443359797805673393355694241178654199004870833441004508384089697567686012480452138130254141309954033123125828550306909224847) (610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (291286605816061487178940137790032214705338937903184013838336784129136319257880881664206888049346144293974741522774602750746453632953692649816064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6768971630252395124823958443359797805673393355694241178654199004870833441004508384089697567686012480452138130254141309954033123125828550306909224847 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728) * (291286605816061487178940137790032214705338937903184013838336784129136319257880881664206888049346144293974741522774602750746453632953692649816064000000000000000000000 : Int) = (198676792360152060891272930376325480604379962837933200387914547307815109400895795371653909235657818819632146910869424349669993943167766900318637365545330876143843877 : Int) * 610872287960364979960288667846641639133730964301538160989095663509986490204303406743854803686462365198397717133969803707933426729256102447947058249728 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))))) + ((q11EdgeS000G000082P06LogUp - q11EdgeS000G000082P06LogDown) / q11EdgeS000G000082P06LogDown)) + ((q11EdgeS000G000082P06LogK : Rat) * L2.hi)) = N3.frac (198676792360152060891272930376325480604379962837933200387914547307815109400895795371653909235657818819632146910869424349669993943167766900318637365545330876143843877) (291286605816061487178940137790032214705338937903184013838336784129136319257880881664206888049346144293974741522774602750746453632953692649816064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (873859817448184461536820413370096644116016813709552041515010352387408957773642644992620664148038432881924224568323808252239360898861077949448192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749939883974 : Int) * 873859817448184461536820413370096644116016813709552041515010352387408957773642644992620664148038432881924224568323808252239360898861077949448192000000000000000000000 ≤ (596030377079652556104780303357353716791706759212490973676489821395540220316568503720670061796035628382554774540932209094790153465739374747712708016663835957220364689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159587329413390827662067359920784090613003789462795895683611895894071007422239105414879951430786782352379365934103080084158630080321978398983798315602279538742001664 rfl
  have hInt115 : (596030377079652556104780303357353716791706759212490973676489821395540220316568503720670061796035628382554774540932209094790153465739374747712708016663835957220364689 : Int) * 1099511627776 < ((749939883974 : Int)+1) * 873859817448184461536820413370096644116016813709552041515010352387408957773642644992620664148038432881924224568323808252239360898861077949448192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714272488034793633874753053449312553503013024246756145831398456493337950351403539577740712717251650529544858634220728168080730818539099550464393684397720461257998335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))))) + ((q11EdgeS000G000082P06LogK : Rat) * L2.lo))) = N3.frac (749939883974) 1099511627776 := root129_rdn_cert (749939883974 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (291286605816061487178940137790032214705338937903184013838336784129136319257880881664206888049346144293974741522774602750746453632953692649816064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749939883976 : Int)-1) * 291286605816061487178940137790032214705338937903184013838336784129136319257880881664206888049346144293974741522774602750746453632953692649816064000000000000000000000 < (198676792360152060891272930376325480604379962837933200387914547307815109400895795371653909235657818819632146910869424349669993943167766900318637365545330876143843877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56441423004252033031873425273157310970772517072036251626836782212709622015378098889426826078402846337410347122233966736442716073409561609828689545430027121880727551 rfl
  have hInt119 : (198676792360152060891272930376325480604379962837933200387914547307815109400895795371653909235657818819632146910869424349669993943167766900318637365545330876143843877 : Int) * 1099511627776 ≤ (749939883976 : Int) * 291286605816061487178940137790032214705338937903184013838336784129136319257880881664206888049346144293974741522774602750746453632953692649816064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234845182811809454147066712516874903734566420831147762211500001916426697242502782774780061970943297956564394400540636014303737559544131039987374454569972878119272448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))))) + ((q11EdgeS000G000082P06LogUp - q11EdgeS000G000082P06LogDown) / q11EdgeS000G000082P06LogDown)) + ((q11EdgeS000G000082P06LogK : Rat) * L2.hi))) = N3.frac (749939883976) 1099511627776 := root129_rup_cert (749939883976 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082P06LogPositive.lo = N3.frac (374969941987) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G000082P06LogPositive.hi = N3.frac (93742485497) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749939883974 : Int) * 549755813888 = (374969941987 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))))) + ((q11EdgeS000G000082P06LogK : Rat) * L2.lo))) = q11EdgeS000G000082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749939883976 : Int) * 137438953472 = (93742485497 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082P06LogY * q11EdgeS000G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P06LogY) * q11EdgeS000G000082P06LogP6) / ((1 : Rat) - (q11EdgeS000G000082P06LogY ^ 2))))) + ((q11EdgeS000G000082P06LogUp - q11EdgeS000G000082P06LogDown) / q11EdgeS000G000082P06LogDown)) + ((q11EdgeS000G000082P06LogK : Rat) * L2.hi))) = q11EdgeS000G000082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082P06LogValue : QI := ⟨((374969941987 : Rat) / 549755813888), ((93742485497 : Rat) / 137438953472)⟩
theorem q11EdgeS000G000082P06LogValue_exact : logI q11EdgeS000G000082P06LogArgument = q11EdgeS000G000082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082P06LogArgument q11EdgeS000G000082P06LogK q11EdgeS000G000082P06LogPositive q11EdgeS000G000082P06LogValue q11EdgeS000G000082P06LogK_exact q11EdgeS000G000082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P06LogArgument = N3.frac (79118450217345023593510953015144834907201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (79118450217345023593510953015144834907201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79118450217345023593510953015144834907200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P06LogPositive.lo = N3.frac (374969941987) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G000082P06LogPositive.hi = N3.frac (93742485497) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G000082P06LogValue.lo = N3.frac (374969941987) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G000082P06LogValue.hi = N3.frac (93742485497) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374969941987 : Int) * 549755813888 = (374969941987 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G000082P06LogPositive.lo = q11EdgeS000G000082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93742485497 : Int) * 137438953472 = (93742485497 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G000082P06LogPositive.hi = q11EdgeS000G000082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082P06AtanMagnitude : Rat := ((281279966168381807649 : Rat) / 175640710000000000)
def q11EdgeS000G000082P06AtanReduced : Rat := ((175640710000000000 : Rat) / 281279966168381807649)
def q11EdgeS000G000082P06AtanRatio : Rat := ((175640710000000000 : Rat) / 281279966168381807649)
def q11EdgeS000G000082P06AtanDown : Rat := ((21455381 : Rat) / 34359738368)
def q11EdgeS000G000082P06AtanUp : Rat := ((686572193 : Rat) / 1099511627776)
def q11EdgeS000G000082P06AtanIndex : Nat := 0
theorem q11EdgeS000G000082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082P06AtanArgument = q11EdgeS000G000082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082P06AtanArgument = N3.frac (281279966168381807649) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (281279966168381807649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281279966168381807649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082P06AtanMagnitude = N3.frac (281279966168381807649) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (281279966168381807649 : Int) * 175640710000000000 = (281279966168381807649 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082P06AtanArgument = q11EdgeS000G000082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082P06AtanMagnitude = q11EdgeS000G000082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G000082P06AtanMagnitude = N3.frac (281279966168381807649) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (281279966168381807649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281104325458381807648 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (281279966168381807649 : Int) = (175640710000000000 : Int) * 1 * (281279966168381807649 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082P06AtanMagnitude) = N3.frac (175640710000000000) (281279966168381807649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082P06AtanReduced = N3.frac (175640710000000000) (281279966168381807649) := rfl
  have hInt14 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 281279966168381807649 = (175640710000000000 : Int) * 281279966168381807649 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082P06AtanMagnitude) = q11EdgeS000G000082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082P06AtanIndex_exact : atIdx q11EdgeS000G000082P06AtanReduced = q11EdgeS000G000082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G000082P06AtanReduced = N3.frac (175640710000000000) (281279966168381807649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (281279966168381807649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281279966168381807648 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 281279966168381807649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279874840488381807648 rfl
  have hBridge13 : q11EdgeS000G000082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082P06AtanIndex]
theorem q11EdgeS000G000082P06AtanRatio_exact : (q11EdgeS000G000082P06AtanReduced - (q11EdgeS000G000082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082P06AtanReduced * ((q11EdgeS000G000082P06AtanIndex : Rat) / 4)) = q11EdgeS000G000082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G000082P06AtanReduced = N3.frac (175640710000000000) (281279966168381807649) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 281279966168381807649) * (281279966168381807649 : Int) = (175640710000000000 : Int) * 281279966168381807649 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082P06AtanReduced - ((q11EdgeS000G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (281279966168381807649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 281279966168381807649 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082P06AtanReduced * ((q11EdgeS000G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082P06AtanReduced * ((q11EdgeS000G000082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (281279966168381807649 : Int) = (175640710000000000 : Int) * 281279966168381807649 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P06AtanReduced - ((q11EdgeS000G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P06AtanReduced * ((q11EdgeS000G000082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (281279966168381807649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082P06AtanRatio = N3.frac (175640710000000000) (281279966168381807649) := rfl
  have hInt35 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (281279966168381807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 281279966168381807649 = (175640710000000000 : Int) * 281279966168381807649 := rfl
  have hBridge38 : ((q11EdgeS000G000082P06AtanReduced - ((q11EdgeS000G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P06AtanReduced * ((q11EdgeS000G000082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082P06AtanDown_exact : rdn q11EdgeS000G000082P06AtanRatio = q11EdgeS000G000082P06AtanDown := by
  have hBridge1 : q11EdgeS000G000082P06AtanRatio = N3.frac (175640710000000000) (281279966168381807649) := rfl
  have hInt2 : 0 < (281279966168381807649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (686572192 : Int) * 281279966168381807649 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17920622189503703392 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((686572192 : Int)+1) * 281279966168381807649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263359343978878104256 rfl
  have hBridge5 : (rdn q11EdgeS000G000082P06AtanRatio) = N3.frac (686572192) 1099511627776 := root129_rdn_cert (686572192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (686572192 : Int) * 34359738368 = (21455381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082P06AtanRatio) = q11EdgeS000G000082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082P06AtanUp_exact : rup q11EdgeS000G000082P06AtanRatio = q11EdgeS000G000082P06AtanUp := by
  have hBridge1 : q11EdgeS000G000082P06AtanRatio = N3.frac (175640710000000000) (281279966168381807649) := rfl
  have hInt2 : 0 < (281279966168381807649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((686572193 : Int)-1) * 281279966168381807649 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17920622189503703391 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (686572193 : Int) * 281279966168381807649 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263359343978878104257 rfl
  have hBridge5 : (rup q11EdgeS000G000082P06AtanRatio) = N3.frac (686572193) 1099511627776 := root129_rup_cert (686572193 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P06AtanUp = N3.frac (686572193) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (686572193 : Int) * 1099511627776 = (686572193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082P06AtanRatio) = q11EdgeS000G000082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082P06AtanH0 : Rat := ((7946971671517838547142343230684335257740057094267790814515439205504614856681190526642478524969068838181584957 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS000G000082P06AtanH1 : Rat := ((2243782045586762733549443937464086518853097821630892965649212257985517390637170028658523 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS000G000082P06AtanH2 : Rat := ((1140334340626207606070457018990671326496227867327698423949464565837 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS000G000082P06AtanH3 : Rat := ((137985819069060839749255324431753569865829519 : Rat) / (693 * 2 ^ 140))
def q11EdgeS000G000082P06AtanH4 : Rat := ((12986503684891159641215 : Rat) / (99 * 2 ^ 70))
def q11EdgeS000G000082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P06AtanP1 : Rat := ((460333373855161 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G000082P06AtanP2 : Rat := ((211906815084875424907406335921 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G000082P06AtanP3 : Rat := ((97547779130922429527231724535327501165538281 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G000082P06AtanP4 : Rat := ((44904498279415586935004130864891175056548869477574694918241 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G000082P06AtanP5 : Rat := ((20671039194236649255688496068893829446265808978482094942472092437870891801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G000082P06AtanP6 : Rat := ((9515569213375225460471632046834966874657578184736462656822146063392277602534484476434961 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G000082P06AtanH6_exact : hsum (-q11EdgeS000G000082P06AtanDown ^ 2) 6 0 = q11EdgeS000G000082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge8 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (-460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082P06AtanH5_exact : hsum (-q11EdgeS000G000082P06AtanDown ^ 2) 5 1 = q11EdgeS000G000082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge8 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (-460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-460333373855161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH6)) = q11EdgeS000G000082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P06AtanDown ^ 2) 5 0 q11EdgeS000G000082P06AtanH6 q11EdgeS000G000082P06AtanH5 q11EdgeS000G000082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f19e5f4ea0eed388 : q11EdgeS000G000082P06AtanH4 = N3.frac (12986503684891159641215) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanH4_exact : hsum (-q11EdgeS000G000082P06AtanDown ^ 2) 4 2 = q11EdgeS000G000082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge8 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (-460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P06AtanH4 = N3.frac (12986503684891159641215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_f19e5f4ea0eed388
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-460333373855161 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-460333373855161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH5) = N3.frac (-460333373855161) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-460333373855161 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12986503684891159641215 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH5)) = N3.frac (12986503684891159641215) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12986503684891159641215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12986503684891159641215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH5)) = q11EdgeS000G000082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P06AtanDown ^ 2) 4 1 q11EdgeS000G000082P06AtanH5 q11EdgeS000G000082P06AtanH4 q11EdgeS000G000082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2b7712fe67249b8 : q11EdgeS000G000082P06AtanH3 = N3.frac (137985819069060839749255324431753569865829519) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanH3_exact : hsum (-q11EdgeS000G000082P06AtanDown ^ 2) 3 3 = q11EdgeS000G000082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge8 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (-460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P06AtanH3 = N3.frac (137985819069060839749255324431753569865829519) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_c2b7712fe67249b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P06AtanH4 = N3.frac (12986503684891159641215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_f19e5f4ea0eed388
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-460333373855161 : Int) * (12986503684891159641215 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-5978121055848428133197179738136060615 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH4) = N3.frac (-5978121055848428133197179738136060615) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-5978121055848428133197179738136060615 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137985819069060839749255324431753569865829519 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH4)) = N3.frac (137985819069060839749255324431753569865829519) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137985819069060839749255324431753569865829519 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137985819069060839749255324431753569865829519 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH4)) = q11EdgeS000G000082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P06AtanDown ^ 2) 3 2 q11EdgeS000G000082P06AtanH4 q11EdgeS000G000082P06AtanH3 q11EdgeS000G000082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5126030b2dca37ae : q11EdgeS000G000082P06AtanH2 = N3.frac (1140334340626207606070457018990671326496227867327698423949464565837) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanH2_exact : hsum (-q11EdgeS000G000082P06AtanDown ^ 2) 2 4 = q11EdgeS000G000082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge8 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (-460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P06AtanH2 = N3.frac (1140334340626207606070457018990671326496227867327698423949464565837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_5126030b2dca37ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P06AtanH3 = N3.frac (137985819069060839749255324431753569865829519) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_c2b7712fe67249b8
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-460333373855161 : Int) * (137985819069060839749255324431753569865829519 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-63519477636228587324904314514691361617511274484270224297559 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH3) = N3.frac (-63519477636228587324904314514691361617511274484270224297559) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-63519477636228587324904314514691361617511274484270224297559 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1140334340626207606070457018990671326496227867327698423949464565837 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH3)) = N3.frac (1140334340626207606070457018990671326496227867327698423949464565837) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1140334340626207606070457018990671326496227867327698423949464565837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1140334340626207606070457018990671326496227867327698423949464565837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH3)) = q11EdgeS000G000082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P06AtanDown ^ 2) 2 3 q11EdgeS000G000082P06AtanH3 q11EdgeS000G000082P06AtanH2 q11EdgeS000G000082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb22fb08ef4ec854 : q11EdgeS000G000082P06AtanH1 = N3.frac (2243782045586762733549443937464086518853097821630892965649212257985517390637170028658523) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanH1_exact : hsum (-q11EdgeS000G000082P06AtanDown ^ 2) 1 5 = q11EdgeS000G000082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge8 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (-460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P06AtanH1 = N3.frac (2243782045586762733549443937464086518853097821630892965649212257985517390637170028658523) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_fb22fb08ef4ec854
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P06AtanH2 = N3.frac (1140334340626207606070457018990671326496227867327698423949464565837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_5126030b2dca37ae
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-460333373855161 : Int) * (1140334340626207606070457018990671326496227867327698423949464565837 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-524933954343362534564917077818318882077474328181396631075262917058774845786734757 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH2) = N3.frac (-524933954343362534564917077818318882077474328181396631075262917058774845786734757) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-524933954343362534564917077818318882077474328181396631075262917058774845786734757 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2243782045586762733549443937464086518853097821630892965649212257985517390637170028658523 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH2)) = N3.frac (2243782045586762733549443937464086518853097821630892965649212257985517390637170028658523) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2243782045586762733549443937464086518853097821630892965649212257985517390637170028658523 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2243782045586762733549443937464086518853097821630892965649212257985517390637170028658523 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH2)) = q11EdgeS000G000082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P06AtanDown ^ 2) 1 4 q11EdgeS000G000082P06AtanH2 q11EdgeS000G000082P06AtanH1 q11EdgeS000G000082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e9a77c2f18ea7f38 : q11EdgeS000G000082P06AtanH0 = N3.frac (7946971671517838547142343230684335257740057094267790814515439205504614856681190526642478524969068838181584957) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanH0_exact : hsum (-q11EdgeS000G000082P06AtanDown ^ 2) 0 6 = q11EdgeS000G000082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge8 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (-460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P06AtanH0 = N3.frac (7946971671517838547142343230684335257740057094267790814515439205504614856681190526642478524969068838181584957) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_e9a77c2f18ea7f38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P06AtanH1 = N3.frac (2243782045586762733549443937464086518853097821630892965649212257985517390637170028658523) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_fb22fb08ef4ec854
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-460333373855161 : Int) * (2243782045586762733549443937464086518853097821630892965649212257985517390637170028658523 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-1032887759240589151171537395992120040593200303279235306122971072908965409333320135761557516665730187203 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH1) = N3.frac (-1032887759240589151171537395992120040593200303279235306122971072908965409333320135761557516665730187203) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-1032887759240589151171537395992120040593200303279235306122971072908965409333320135761557516665730187203 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7946971671517838547142343230684335257740057094267790814515439205504614856681190526642478524969068838181584957 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH1)) = N3.frac (7946971671517838547142343230684335257740057094267790814515439205504614856681190526642478524969068838181584957) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7946971671517838547142343230684335257740057094267790814515439205504614856681190526642478524969068838181584957 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7946971671517838547142343230684335257740057094267790814515439205504614856681190526642478524969068838181584957 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P06AtanDown ^ 2)) * q11EdgeS000G000082P06AtanH1)) = q11EdgeS000G000082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P06AtanDown ^ 2) 0 5 q11EdgeS000G000082P06AtanH1 q11EdgeS000G000082P06AtanH0 q11EdgeS000G000082P06AtanH1_exact hBridge33
theorem q11EdgeS000G000082P06AtanP0_exact : (q11EdgeS000G000082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01b5a0e8d77a9318 : q11EdgeS000G000082P06AtanP1 = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanP1_exact : (q11EdgeS000G000082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G000082P06AtanP1 = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_01b5a0e8d77a9318
  have hBridge2 : q11EdgeS000G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge10 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (460333373855161 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P06AtanP0 * (q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (460333373855161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (460333373855161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P06AtanP0 * (q11EdgeS000G000082P06AtanDown ^ 2)) = q11EdgeS000G000082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06AtanDown ^ 2) 0 q11EdgeS000G000082P06AtanP0 q11EdgeS000G000082P06AtanP1 q11EdgeS000G000082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8072ea45f2d9dcd : q11EdgeS000G000082P06AtanP2 = N3.frac (211906815084875424907406335921) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanP2_exact : (q11EdgeS000G000082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G000082P06AtanP2 = N3.frac (211906815084875424907406335921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f8072ea45f2d9dcd
  have hBridge2 : q11EdgeS000G000082P06AtanP1 = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_01b5a0e8d77a9318
  have hBridge3 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge10 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (460333373855161 : Int) * (460333373855161 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (211906815084875424907406335921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P06AtanP1 * (q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (211906815084875424907406335921) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (211906815084875424907406335921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (211906815084875424907406335921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P06AtanP1 * (q11EdgeS000G000082P06AtanDown ^ 2)) = q11EdgeS000G000082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06AtanDown ^ 2) 1 q11EdgeS000G000082P06AtanP1 q11EdgeS000G000082P06AtanP2 q11EdgeS000G000082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a4f9de62430c063c : q11EdgeS000G000082P06AtanP3 = N3.frac (97547779130922429527231724535327501165538281) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanP3_exact : (q11EdgeS000G000082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G000082P06AtanP3 = N3.frac (97547779130922429527231724535327501165538281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a4f9de62430c063c
  have hBridge2 : q11EdgeS000G000082P06AtanP2 = N3.frac (211906815084875424907406335921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f8072ea45f2d9dcd
  have hBridge3 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge10 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (211906815084875424907406335921 : Int) * (460333373855161 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (97547779130922429527231724535327501165538281 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P06AtanP2 * (q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (97547779130922429527231724535327501165538281) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97547779130922429527231724535327501165538281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (97547779130922429527231724535327501165538281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P06AtanP2 * (q11EdgeS000G000082P06AtanDown ^ 2)) = q11EdgeS000G000082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06AtanDown ^ 2) 2 q11EdgeS000G000082P06AtanP2 q11EdgeS000G000082P06AtanP3 q11EdgeS000G000082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9682efa30bd85b97 : q11EdgeS000G000082P06AtanP4 = N3.frac (44904498279415586935004130864891175056548869477574694918241) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanP4_exact : (q11EdgeS000G000082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G000082P06AtanP4 = N3.frac (44904498279415586935004130864891175056548869477574694918241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_9682efa30bd85b97
  have hBridge2 : q11EdgeS000G000082P06AtanP3 = N3.frac (97547779130922429527231724535327501165538281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a4f9de62430c063c
  have hBridge3 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge10 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97547779130922429527231724535327501165538281 : Int) * (460333373855161 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (44904498279415586935004130864891175056548869477574694918241 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P06AtanP3 * (q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (44904498279415586935004130864891175056548869477574694918241) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44904498279415586935004130864891175056548869477574694918241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (44904498279415586935004130864891175056548869477574694918241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P06AtanP3 * (q11EdgeS000G000082P06AtanDown ^ 2)) = q11EdgeS000G000082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06AtanDown ^ 2) 3 q11EdgeS000G000082P06AtanP3 q11EdgeS000G000082P06AtanP4 q11EdgeS000G000082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1bd16b2934582048 : q11EdgeS000G000082P06AtanP5 = N3.frac (20671039194236649255688496068893829446265808978482094942472092437870891801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanP5_exact : (q11EdgeS000G000082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G000082P06AtanP5 = N3.frac (20671039194236649255688496068893829446265808978482094942472092437870891801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_1bd16b2934582048
  have hBridge2 : q11EdgeS000G000082P06AtanP4 = N3.frac (44904498279415586935004130864891175056548869477574694918241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_9682efa30bd85b97
  have hBridge3 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge10 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44904498279415586935004130864891175056548869477574694918241 : Int) * (460333373855161 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (20671039194236649255688496068893829446265808978482094942472092437870891801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P06AtanP4 * (q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (20671039194236649255688496068893829446265808978482094942472092437870891801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20671039194236649255688496068893829446265808978482094942472092437870891801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (20671039194236649255688496068893829446265808978482094942472092437870891801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P06AtanP4 * (q11EdgeS000G000082P06AtanDown ^ 2)) = q11EdgeS000G000082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06AtanDown ^ 2) 4 q11EdgeS000G000082P06AtanP4 q11EdgeS000G000082P06AtanP5 q11EdgeS000G000082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d494035959af0399 : q11EdgeS000G000082P06AtanP6 = N3.frac (9515569213375225460471632046834966874657578184736462656822146063392277602534484476434961) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanP6_exact : (q11EdgeS000G000082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G000082P06AtanP6 = N3.frac (9515569213375225460471632046834966874657578184736462656822146063392277602534484476434961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_d494035959af0399
  have hBridge2 : q11EdgeS000G000082P06AtanP5 = N3.frac (20671039194236649255688496068893829446265808978482094942472092437870891801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_1bd16b2934582048
  have hBridge3 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21455381 : Int) * (21455381 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (460333373855161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P06AtanDown ^ 2) = (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanDown) := pow_two q11EdgeS000G000082P06AtanDown
  have hBridge10 : (q11EdgeS000G000082P06AtanDown ^ 2) = N3.frac (460333373855161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20671039194236649255688496068893829446265808978482094942472092437870891801 : Int) * (460333373855161 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (9515569213375225460471632046834966874657578184736462656822146063392277602534484476434961 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P06AtanP5 * (q11EdgeS000G000082P06AtanDown ^ 2)) = N3.frac (9515569213375225460471632046834966874657578184736462656822146063392277602534484476434961) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9515569213375225460471632046834966874657578184736462656822146063392277602534484476434961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (9515569213375225460471632046834966874657578184736462656822146063392277602534484476434961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P06AtanP5 * (q11EdgeS000G000082P06AtanDown ^ 2)) = q11EdgeS000G000082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P06AtanDown ^ 2) 5 q11EdgeS000G000082P06AtanP5 q11EdgeS000G000082P06AtanP6 q11EdgeS000G000082P06AtanP5_exact hBridge19
def q11EdgeS000G000082P06AtanSeries : QI := ⟨((2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Rat) / (45045 * 2 ^ 455)), ((2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G000082P06AtanShifted : QI := ⟨((2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Rat) / (45045 * 2 ^ 455)), ((2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G000082P06AtanPositive : QI := ⟨((125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351 : Rat) / (859165191650390625 * 2 ^ 455)), ((125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS000G000082P06AtanValue : QI := ⟨((1726422254075 : Rat) / 1099511627776), ((1726422254077 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dca3764a21065b89 : q11EdgeS000G000082P06AtanSeries.lo = N3.frac (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5627829cf6d3ec4a : q11EdgeS000G000082P06AtanSeries.hi = N3.frac (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanSeries_exact : atser q11EdgeS000G000082P06AtanRatio = q11EdgeS000G000082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082P06AtanRatio q11EdgeS000G000082P06AtanDown q11EdgeS000G000082P06AtanUp q11EdgeS000G000082P06AtanH0 q11EdgeS000G000082P06AtanP6 q11EdgeS000G000082P06AtanSeries
    q11EdgeS000G000082P06AtanDown_exact q11EdgeS000G000082P06AtanUp_exact q11EdgeS000G000082P06AtanH0_exact q11EdgeS000G000082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P06AtanDown = N3.frac (21455381) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G000082P06AtanUp = N3.frac (686572193) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P06AtanH0 = N3.frac (7946971671517838547142343230684335257740057094267790814515439205504614856681190526642478524969068838181584957) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_e9a77c2f18ea7f38
  have hBridge7 : q11EdgeS000G000082P06AtanP6 = N3.frac (9515569213375225460471632046834966874657578184736462656822146063392277602534484476434961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_d494035959af0399
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (21455381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21455381 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21455381 : Int) * (7946971671517838547142343230684335257740057094267790814515439205504614856681190526642478524969068838181584957 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (170505305008622074325425435247103303686546123919268367953729078536438809008355338282705027537529385138413252436303617 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanH0) = N3.frac (170505305008622074325425435247103303686546123919268367953729078536438809008355338282705027537529385138413252436303617) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21455381 : Int) * (9515569213375225460471632046834966874657578184736462656822146063392277602534484476434961 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (204160162904835758215319305256654058418157584490809190894391393027731468420143930080497609975141 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanP6) = N3.frac (204160162904835758215319305256654058418157584490809190894391393027731468420143930080497609975141) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (204160162904835758215319305256654058418157584490809190894391393027731468420143930080497609975141 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (204160162904835758215319305256654058418157584490809190894391393027731468420143930080497609975141 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanP6) / (13 : Rat)) = N3.frac (204160162904835758215319305256654058418157584490809190894391393027731468420143930080497609975141) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((170505305008622074325425435247103303686546123919268367953729078536438809008355338282705027537529385138413252436303617 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (204160162904835758215319305256654058418157584490809190894391393027731468420143930080497609975141 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanH0) - ((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanP6) / (13 : Rat))) = N3.frac (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((170505305008622074325425435247103303686546123919268367953729078536438809008355338282705027537529385138413252436303617 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (204160162904835758215319305256654058418157584490809190894391393027731468420143930080497609975141 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (2616862746953593863433236575938863136458486007353712816703479815336248228971562973943739507472512799781781027035310539853581322530047763469 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanH0) + ((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanP6) / (13 : Rat))) = N3.frac (2616862746953593863433236575938863136458486007353712816703479815336248228971562973943739507472512799781781027035310539853581322530047763469) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((686572193 : Int) * 34359738368 - (21455381 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G000082P06AtanUp - q11EdgeS000G000082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2616862746953593863433236575938863136458486007353712816703479815336248228971562973943739507472512799781781027035310539853581322530047763469 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanH0) + ((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P06AtanUp - q11EdgeS000G000082P06AtanDown)) = N3.frac (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082P06AtanSeries.lo = N3.frac (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dca3764a21065b89
  have hBridge52 : q11EdgeS000G000082P06AtanSeries.hi = N3.frac (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5627829cf6d3ec4a
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanH0) - ((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanP6) / (13 : Rat))) = q11EdgeS000G000082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanH0) + ((q11EdgeS000G000082P06AtanDown * q11EdgeS000G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P06AtanUp - q11EdgeS000G000082P06AtanDown)) = q11EdgeS000G000082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d088662ce90ea848 : q11EdgeS000G000082P06AtanShifted.lo = N3.frac (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d408a84ffd8478e3 : q11EdgeS000G000082P06AtanShifted.hi = N3.frac (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanShifted_exact : atanS q11EdgeS000G000082P06AtanReduced = q11EdgeS000G000082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082P06AtanReduced q11EdgeS000G000082P06AtanRatio q11EdgeS000G000082P06AtanIndex q11EdgeS000G000082P06AtanSeries q11EdgeS000G000082P06AtanShifted
    q11EdgeS000G000082P06AtanIndex_exact q11EdgeS000G000082P06AtanRatio_exact q11EdgeS000G000082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P06AtanSeries.lo = N3.frac (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dca3764a21065b89
  have hBridge5 : q11EdgeS000G000082P06AtanSeries.hi = N3.frac (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5627829cf6d3ec4a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082P06AtanSeries.lo) = N3.frac (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082P06AtanSeries.hi) = N3.frac (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082P06AtanShifted.lo = N3.frac (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d088662ce90ea848
  have hBridge17 : q11EdgeS000G000082P06AtanShifted.hi = N3.frac (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d408a84ffd8478e3
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082P06AtanSeries.lo) = q11EdgeS000G000082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082P06AtanSeries.hi) = q11EdgeS000G000082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b0d9185622d289fd : q11EdgeS000G000082P06AtanPositive.lo = N3.frac (125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c33e47a4555d990d : q11EdgeS000G000082P06AtanPositive.hi = N3.frac (125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P06AtanPositive_exact : atanP q11EdgeS000G000082P06AtanMagnitude = q11EdgeS000G000082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082P06AtanMagnitude q11EdgeS000G000082P06AtanReduced q11EdgeS000G000082P06AtanShifted q11EdgeS000G000082P06AtanPositive
    q11EdgeS000G000082P06AtanReduced_exact q11EdgeS000G000082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P06AtanMagnitude = N3.frac (281279966168381807649) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (281279966168381807649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281104325458381807648 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082P06AtanShifted.lo = N3.frac (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d088662ce90ea848
  have hBridge24 : q11EdgeS000G000082P06AtanShifted.hi = N3.frac (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d408a84ffd8478e3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (2616862750765083926045300337831858342901515957954735401551613898238904866812920908822414012777555741766673827798158046498980000906394838029 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P06AtanShifted.hi) = N3.frac (125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (2616862746953593863433236575938863136457071177424782304899047652550819616346725141883218199779614667428098847959158942418123474092920036339 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P06AtanShifted.lo) = N3.frac (125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082P06AtanPositive.lo = N3.frac (125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b0d9185622d289fd
  have hBridge46 : q11EdgeS000G000082P06AtanPositive.hi = N3.frac (125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c33e47a4555d990d
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P06AtanShifted.hi) = q11EdgeS000G000082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P06AtanShifted.lo) = q11EdgeS000G000082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082P06AtanValue_exact : atanI q11EdgeS000G000082P06AtanArgument = q11EdgeS000G000082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082P06AtanArgument q11EdgeS000G000082P06AtanMagnitude q11EdgeS000G000082P06AtanPositive q11EdgeS000G000082P06AtanValue
    q11EdgeS000G000082P06AtanMagnitude_exact q11EdgeS000G000082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P06AtanArgument = N3.frac (281279966168381807649) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (281279966168381807649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281279966168381807649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P06AtanPositive.lo = N3.frac (125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b0d9185622d289fd
  have hBridge10 : q11EdgeS000G000082P06AtanPositive.hi = N3.frac (125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c33e47a4555d990d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1726422254075 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4309806642217401838845671286933370665750183639192859898274615704856765775611672170700711658907634182658410430801571988465101709892144931634255310803173376 rfl
  have hInt13 : (125508141809070348924447953473645471301153396906507036354155245288577799927605373590992433890685952331596441808903322950369194494498713618300786752053349351 : Int) * 1099511627776 < ((1726422254075 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75622933435652745584968515544890760803878173519401480984000106028766028982855147790794102499787384886395661311762539303078028491184386268365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS000G000082P06AtanPositive.lo) = N3.frac (1726422254075) 1099511627776 := root129_rdn_cert (1726422254075 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1726422254077 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4309807081652287616920265232538189350005024203752255514846317220749321262190754657709548569272990863844367182246237817258048732970526483114070347121426431 rfl
  have hInt17 : (125508141809143047328446632672422978837711792120079951588084437303361099185774723650903742364695684904654087063852052392639835194070250658860560813703263257 : Int) * 1099511627776 ≤ (1726422254077 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75622932996217859806893921599285942119623332954842085367428404512873473496276065303785265589422028205209704560317873474285081468106004716885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS000G000082P06AtanPositive.hi) = N3.frac (1726422254077) 1099511627776 := root129_rup_cert (1726422254077 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082P06AtanValue.lo = N3.frac (1726422254075) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G000082P06AtanValue.hi = N3.frac (1726422254077) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726422254075 : Int) * 1099511627776 = (1726422254075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082P06AtanPositive.lo) = q11EdgeS000G000082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726422254077 : Int) * 1099511627776 = (1726422254077 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082P06AtanPositive.hi) = q11EdgeS000G000082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082P06 : EV := ⟨⟨((-1017479004541 : Rat) / 1099511627776), ((-508739502269 : Rat) / 549755813888)⟩, ⟨((374969941987 : Rat) / 1099511627776), ((93742485497 : Rat) / 274877906944)⟩, ⟨((1726422254075 : Rat) / 1099511627776), ((1726422254077 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G000082P06AtU_exact : edge q11EdgeS000G000082P06U q11EdgeS000G000082Y = q11EdgeS000G000082P06 := by
  refine q11Edge082_exact q11EdgeS000G000082P06U q11EdgeS000G000082Y q11EdgeS000G000082P06LogArgument q11EdgeS000G000082P06AtanArgument q11EdgeS000G000082P06LogValue q11EdgeS000G000082P06AtanValue q11EdgeS000G000082P06
    q11EdgeS000G000082P06LogArgument_exact q11EdgeS000G000082P06AtanArgument_exact q11EdgeS000G000082P06LogValue_exact q11EdgeS000G000082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P06U = N3.frac (281279966168381807649) (200000029413683005000) := rfl
  have hBridge5 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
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
  have hInt17 : 0 < (200000029413683005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200000029413683004999 rfl
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (281279966168381807649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281279966168381807649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082P06LogValue.lo = N3.frac (374969941987) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G000082P06LogValue.hi = N3.frac (93742485497) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374969941987 : Int) * (1099511627776 : Int) = (374969941987 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.lo) = N3.frac (374969941987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (93742485497 : Int) * (274877906944 : Int) = (93742485497 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.hi) = N3.frac (93742485497) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082P06AtanValue.lo = N3.frac (1726422254075) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G000082P06AtanValue.hi = N3.frac (1726422254077) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374969941987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724541685789 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724541685789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (281279966168381807649 : Int) * (-724541685789 : Int) * (219902357895886479714817146880000 : Int) = (-203799060866312241944205594800061 : Int) * 200000029413683005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.lo) - (1 : Rat))) = N3.frac (-203799060866312241944205594800061) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (1726422254075 : Int) * (343597434212322624554401792 : Int) = (473796922602395926953125 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082P06AtanValue.lo) = N3.frac (473796922602395926953125) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203799060866312241944205594800061 : Int) * 343597434212322624554401792 + (473796922602395926953125 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (-203495830835846708550955594800061 : Int) * 219902357895886479714817146880000 * 343597434212322624554401792 := rfl
  have hBridge57 : ((q11EdgeS000G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P06AtanValue.lo)) = N3.frac (-203495830835846708550955594800061) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((93742485497 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181135421447 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.hi) - (1 : Rat)) = N3.frac (-181135421447) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (54975589473971619928704286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (281279966168381807649 : Int) * (-181135421447 : Int) * (54975589473971619928704286720000 : Int) = (-50949765216507740494509303248103 : Int) * 200000029413683005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.hi) - (1 : Rat))) = N3.frac (-50949765216507740494509303248103) (54975589473971619928704286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (1726422254077 : Int) * (343597434212322624554401792 : Int) = (473796922602944804171875 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082P06AtanValue.hi) = N3.frac (473796922602944804171875) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (54975589473971619928704286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (54975589473971619928704286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50949765216507740494509303248103 : Int) * 343597434212322624554401792 + (473796922602944804171875 : Int) * 54975589473971619928704286720000) * (54975589473971619928704286720000 : Int) = (-50873957708891269325841803248103 : Int) * 54975589473971619928704286720000 * 343597434212322624554401792 := rfl
  have hBridge77 : ((q11EdgeS000G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P06AtanValue.hi)) = N3.frac (-50873957708891269325841803248103) (54975589473971619928704286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1017479004541 : Int) * 219902357895886479714817146880000 ≤ (-203495830835846708550955594800061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173937528899895896390832607985664 rfl
  have hInt80 : (-203495830835846708550955594800061 : Int) * 1099511627776 < ((-1017479004541 : Int)+1) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45964828995990583323984538894335 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P06AtanValue.lo))) = N3.frac (-1017479004541) 1099511627776 := root129_rdn_cert (-1017479004541 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (54975589473971619928704286720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1017479004538 : Int)-1) * 54975589473971619928704286720000 < (-50873957708891269325841803248103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10947411144152573178783907971071 rfl
  have hInt84 : (-50873957708891269325841803248103 : Int) * 1099511627776 ≤ (-1017479004538 : Int) * 54975589473971619928704286720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44028178329819046749920378748928 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P06AtanValue.hi))) = N3.frac (-1017479004538) 1099511627776 := root129_rup_cert (-1017479004538 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082P06.g.lo = N3.frac (-1017479004541) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1017479004541 : Int) * 1099511627776 = (-1017479004541 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P06AtanValue.lo))) = q11EdgeS000G000082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082P06.g.hi = N3.frac (-508739502269) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1017479004538 : Int) * 549755813888 = (-508739502269 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P06AtanValue.hi))) = q11EdgeS000G000082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082P06.l.lo = N3.frac (374969941987) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374969941987 : Int) * 1099511627776 = (374969941987 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.lo) = q11EdgeS000G000082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082P06.l.hi = N3.frac (93742485497) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (93742485497 : Int) * 274877906944 = (93742485497 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P06LogValue.hi) = q11EdgeS000G000082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082P06.a.lo = N3.frac (1726422254075) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726422254075 : Int) * 1099511627776 = (1726422254075 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G000082P06AtanValue.lo = q11EdgeS000G000082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082P06.a.hi = N3.frac (1726422254077) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726422254077 : Int) * 1099511627776 = (1726422254077 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G000082P06AtanValue.hi = q11EdgeS000G000082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082P06_exact : edge (q11EdgeS000G000082X - pinnedEdge 6) q11EdgeS000G000082Y = q11EdgeS000G000082P06 := by
  rw [q11EdgeS000G000082P06U_exact]
  exact q11EdgeS000G000082P06AtU_exact

end Li2Lean.P0.Q11Data
end
