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
def q11EdgeS000G000082P08U : Rat := ((231279958814961056399 : Rat) / 200000029413683005000)
def q11EdgeS000G000082P08LogArgument : Rat := ((53490450199109091759454225930974058847201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082P08AtanArgument : Rat := ((33039994116423008057 : Rat) / 25091530000000000)
theorem q11EdgeS000G000082P08U_exact : q11EdgeS000G000082X - pinnedEdge 8 = q11EdgeS000G000082P08U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 32 - (40 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (231279958814961056399 : Int) * 200000029413683005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G000082X - pinnedEdge 8) = N3.frac (231279958814961056399) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082P08U = N3.frac (231279958814961056399) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (231279958814961056399 : Int) * 200000029413683005000 = (231279958814961056399 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X - pinnedEdge 8) = q11EdgeS000G000082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082P08LogArgument_exact : q11EdgeS000G000082P08U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082P08LogArgument := by
  have hBridge1 : q11EdgeS000G000082P08U = N3.frac (231279958814961056399) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231279958814961056399 : Int) * (231279958814961056399 : Int) * (40000011765474067164747918625830025000000 : Int) = (53490419349450082455354225930974058847201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082P08U * q11EdgeS000G000082P08U) = N3.frac (53490419349450082455354225930974058847201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08U ^ 2) = (q11EdgeS000G000082P08U * q11EdgeS000G000082P08U) := pow_two q11EdgeS000G000082P08U
  have hBridge8 : (q11EdgeS000G000082P08U ^ 2) = N3.frac (53490419349450082455354225930974058847201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((53490419349450082455354225930974058847201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (53490450199109091759454225930974058847201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082P08U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (53490450199109091759454225930974058847201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082P08LogArgument = N3.frac (53490450199109091759454225930974058847201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53490450199109091759454225930974058847201 : Int) * 40000011765474067164747918625830025000000 = (53490450199109091759454225930974058847201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082P08U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082P08AtanArgument_exact : q11EdgeS000G000082P08U / q11EdgeS000G000082Y = q11EdgeS000G000082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G000082P08U = N3.frac (231279958814961056399) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (231279958814961056399 : Int) * 40000005882736601 * (25091530000000000 : Int) = (33039994116423008057 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082P08U / q11EdgeS000G000082Y) = N3.frac (33039994116423008057) (25091530000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082P08AtanArgument = N3.frac (33039994116423008057) (25091530000000000) := rfl
  have hInt10 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33039994116423008057 : Int) * 25091530000000000 = (33039994116423008057 : Int) * 25091530000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082P08U / q11EdgeS000G000082Y) = q11EdgeS000G000082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082P08LogK : Int := 1
def q11EdgeS000G000082P08LogDown : Rat := ((735166933371 : Rat) / 1099511627776)
def q11EdgeS000G000082P08LogUp : Rat := ((183791733343 : Rat) / 274877906944)
def q11EdgeS000G000082P08LogY : Rat := ((-364344694405 : Rat) / 1834678561147)
theorem q11EdgeS000G000082P08LogK_exact : logRed q11EdgeS000G000082P08LogArgument = q11EdgeS000G000082P08LogK := by
  have hBridge1 : q11EdgeS000G000082P08LogArgument = N3.frac (53490450199109091759454225930974058847201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11587162830322363352018635562568159007199 : Int) * 53490450199109091759454225930974058847201 + (15495059350440184279868651254853246592104 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082P08LogArgument.num = (53490450199109091759454225930974058847201 : Int) ∧ q11EdgeS000G000082P08LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (-11587162830322363352018635562568159007199) (15495059350440184279868651254853246592104) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53490450199109091759454225930974058847201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53490450199109091759454225930974058847201 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53490450199109091759454225930974058847201 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (53490450199109091759454225930974058847201 : Int) * 1 * (80000023530948134329495837251660050000000 : Int) = (53490450199109091759454225930974058847201 : Int) * 40000011765474067164747918625830025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082P08LogArgument / pow2z (1 : Int)) = N3.frac (53490450199109091759454225930974058847201) (80000023530948134329495837251660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (53490450199109091759454225930974058847201 : Int) * 3 ≤ (4 : Int) * 80000023530948134329495837251660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159528743526465262039620671213718023458397 rfl
  have hBridge42 : (q11EdgeS000G000082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80000023530948134329495837251660050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80000023530948134329495837251660049999999 rfl
  have hInt45 : (2 : Int) * 80000023530948134329495837251660050000000 ≤ (53490450199109091759454225930974058847201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471303535431006619371003289602076541603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G000082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53490450199109091759454225930974058847201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G000082P08LogDown_exact : rdn (q11EdgeS000G000082P08LogArgument / pow2z q11EdgeS000G000082P08LogK) = q11EdgeS000G000082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P08LogArgument = N3.frac (53490450199109091759454225930974058847201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80000023530948134329495837251660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53490450199109091759454225930974058847201 : Int) * 1 * (80000023530948134329495837251660050000000 : Int) = (53490450199109091759454225930974058847201 : Int) * 40000011765474067164747918625830025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P08LogArgument / pow2z q11EdgeS000G000082P08LogK) = N3.frac (53490450199109091759454225930974058847201) (80000023530948134329495837251660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80000023530948134329495837251660050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735166933371 : Int) * 80000023530948134329495837251660050000000 ≤ (53490450199109091759454225930974058847201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38521558369239845914332722823057021454976 rfl
  have hInt18 : (53490450199109091759454225930974058847201 : Int) * 1099511627776 < ((735166933371 : Int)+1) * 80000023530948134329495837251660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41478465161708288415163114428603028545023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082P08LogArgument / pow2z q11EdgeS000G000082P08LogK)) = N3.frac (735166933371) 1099511627776 := root129_rdn_cert (735166933371 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P08LogDown = N3.frac (735166933371) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735166933371 : Int) * 1099511627776 = (735166933371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082P08LogArgument / pow2z q11EdgeS000G000082P08LogK)) = q11EdgeS000G000082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P08LogUp_exact : rup (q11EdgeS000G000082P08LogArgument / pow2z q11EdgeS000G000082P08LogK) = q11EdgeS000G000082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P08LogArgument = N3.frac (53490450199109091759454225930974058847201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80000023530948134329495837251660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53490450199109091759454225930974058847201 : Int) * 1 * (80000023530948134329495837251660050000000 : Int) = (53490450199109091759454225930974058847201 : Int) * 40000011765474067164747918625830025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P08LogArgument / pow2z q11EdgeS000G000082P08LogK) = N3.frac (53490450199109091759454225930974058847201) (80000023530948134329495837251660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80000023530948134329495837251660050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735166933372 : Int)-1) * 80000023530948134329495837251660050000000 < (53490450199109091759454225930974058847201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38521558369239845914332722823057021454975 rfl
  have hInt18 : (53490450199109091759454225930974058847201 : Int) * 1099511627776 ≤ (735166933372 : Int) * 80000023530948134329495837251660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41478465161708288415163114428603028545024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082P08LogArgument / pow2z q11EdgeS000G000082P08LogK)) = N3.frac (735166933372) 1099511627776 := root129_rup_cert (735166933372 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P08LogUp = N3.frac (183791733343) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735166933372 : Int) * 274877906944 = (183791733343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082P08LogArgument / pow2z q11EdgeS000G000082P08LogK)) = q11EdgeS000G000082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P08LogY_exact : logCoordinate q11EdgeS000G000082P08LogDown = q11EdgeS000G000082P08LogY := by
  have hBridge1 : q11EdgeS000G000082P08LogDown = N3.frac (735166933371) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735166933371 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364344694405 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082P08LogDown - (1 : Rat)) = N3.frac (-364344694405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735166933371 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834678561147 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082P08LogDown + (1 : Rat)) = N3.frac (1834678561147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364344694405 : Int) * 1099511627776 * (1834678561147 : Int) = (-364344694405 : Int) * 1099511627776 * (1834678561147 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082P08LogDown - (1 : Rat)) / (q11EdgeS000G000082P08LogDown + (1 : Rat))) = N3.frac (-364344694405) (1834678561147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082P08LogDown = ((q11EdgeS000G000082P08LogDown - (1 : Rat)) / (q11EdgeS000G000082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082P08LogDown = N3.frac (-364344694405) (1834678561147) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt23 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364344694405 : Int) * 1834678561147 = (-364344694405 : Int) * 1834678561147 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082P08LogDown = q11EdgeS000G000082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082P08LogH0 : Rat := ((303488466668923300144332654342506579279933080288001988597729723345569595552294590292099432613485519188868404828751188778872732 : Rat) / 299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957)
def q11EdgeS000G000082P08LogH1 : Rat := ((30376672831826965778281294463993586922467300101649697527778905615275558176469514288145764946419058151 : Rat) / 88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573)
def q11EdgeS000G000082P08LogH2 : Rat := ((27197838416109237272598576672982742407108826222995229065585397913736965669472 : Rat) / 132148779249265671846673740650778678061431265709102022372409455282455552747985)
def q11EdgeS000G000082P08LogH3 : Rat := ((1157212201048940254621960426792008390479345621185919 : Rat) / 7851871419013257118796279675080278008844237730690533)
def q11EdgeS000G000082P08LogH4 : Rat := ((38221223157126343942247924 : Rat) / 333238496850510195577605291)
def q11EdgeS000G000082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P08LogP1 : Rat := ((132747056341072838304025 : Rat) / 3366045422732426217955609)
def q11EdgeS000G000082P08LogP2 : Rat := ((17621780967219966449177384429563583238331200625 : Rat) / 11330261787897917920340951912092753259515494560881)
def q11EdgeS000G000082P08LogP3 : Rat := ((2339239550885593901008632290449568612218829973659031375149767020015625 : Rat) / 38138175829513902408852450404265130753659816943463787120464489259005931529)
def q11EdgeS000G000082P08LogP4 : Rat := ((310527164456675856264033596734215113298279401316921876347943989188028019135439941354000390625 : Rat) / 128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161)
def q11EdgeS000G000082P08LogP5 : Rat := ((41221566995563940817068802167553164127212135032519347811798472993262055299827020902489231372133354053727312509765625 : Rat) / 432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049)
def q11EdgeS000G000082P08LogP6 : Rat := ((5472041676427435057740631647957123564829472196779794332412554956491935463921509164657347827180776628449412311939779890753110619375244140625 : Rat) / 1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841)
theorem q11EdgeS000G000082P08LogH6_exact : hsum (q11EdgeS000G000082P08LogY ^ 2) 6 0 = q11EdgeS000G000082P08LogH6 := by
  have hBridge1 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt2 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge6 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge8 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082P08LogH5_exact : hsum (q11EdgeS000G000082P08LogY ^ 2) 5 1 = q11EdgeS000G000082P08LogH5 := by
  have hBridge1 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt2 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge6 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge8 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132747056341072838304025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3366045422732426217955609 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH6)) = q11EdgeS000G000082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 5 0 q11EdgeS000G000082P08LogH6 q11EdgeS000G000082P08LogH5 q11EdgeS000G000082P08LogH6_exact hBridge32
theorem q11EdgeS000G000082P08LogH4_exact : hsum (q11EdgeS000G000082P08LogY ^ 2) 4 2 = q11EdgeS000G000082P08LogH4 := by
  have hBridge1 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt2 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge6 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge8 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P08LogH4 = N3.frac (38221223157126343942247924) (333238496850510195577605291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37026499650056688397511699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132747056341072838304025 : Int) * (1 : Int) * (37026499650056688397511699 : Int) = (132747056341072838304025 : Int) * 3366045422732426217955609 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH5) = N3.frac (132747056341072838304025) (37026499650056688397511699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37026499650056688397511699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333238496850510195577605291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37026499650056688397511699 + (132747056341072838304025 : Int) * 9) * (333238496850510195577605291 : Int) = (38221223157126343942247924 : Int) * 9 * 37026499650056688397511699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH5)) = N3.frac (38221223157126343942247924) (333238496850510195577605291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333238496850510195577605291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333238496850510195577605291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38221223157126343942247924 : Int) * 333238496850510195577605291 = (38221223157126343942247924 : Int) * 333238496850510195577605291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH5)) = q11EdgeS000G000082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 4 1 q11EdgeS000G000082P08LogH5 q11EdgeS000G000082P08LogH4 q11EdgeS000G000082P08LogH5_exact hBridge32
theorem q11EdgeS000G000082P08LogH3_exact : hsum (q11EdgeS000G000082P08LogY ^ 2) 3 3 = q11EdgeS000G000082P08LogH3 := by
  have hBridge1 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt2 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge6 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge8 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P08LogH3 = N3.frac (1157212201048940254621960426792008390479345621185919) (7851871419013257118796279675080278008844237730690533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P08LogH4 = N3.frac (38221223157126343942247924) (333238496850510195577605291) := rfl
  have hInt19 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333238496850510195577605291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1121695917001893874113754239297182572692033961527219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132747056341072838304025 : Int) * (38221223157126343942247924 : Int) * (1121695917001893874113754239297182572692033961527219 : Int) = (5073754863863768644029455356403688255330237094100 : Int) * 3366045422732426217955609 * 333238496850510195577605291 := rfl
  have hBridge23 : ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH4) = N3.frac (5073754863863768644029455356403688255330237094100) (1121695917001893874113754239297182572692033961527219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1121695917001893874113754239297182572692033961527219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7851871419013257118796279675080278008844237730690533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1121695917001893874113754239297182572692033961527219 + (5073754863863768644029455356403688255330237094100 : Int) * 7) * (7851871419013257118796279675080278008844237730690533 : Int) = (1157212201048940254621960426792008390479345621185919 : Int) * 7 * 1121695917001893874113754239297182572692033961527219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH4)) = N3.frac (1157212201048940254621960426792008390479345621185919) (7851871419013257118796279675080278008844237730690533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7851871419013257118796279675080278008844237730690533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7851871419013257118796279675080278008844237730690533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1157212201048940254621960426792008390479345621185919 : Int) * 7851871419013257118796279675080278008844237730690533 = (1157212201048940254621960426792008390479345621185919 : Int) * 7851871419013257118796279675080278008844237730690533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH4)) = q11EdgeS000G000082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 3 2 q11EdgeS000G000082P08LogH4 q11EdgeS000G000082P08LogH3 q11EdgeS000G000082P08LogH4_exact hBridge32
theorem q11EdgeS000G000082P08LogH2_exact : hsum (q11EdgeS000G000082P08LogY ^ 2) 2 4 = q11EdgeS000G000082P08LogH2 := by
  have hBridge1 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt2 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge6 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge8 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P08LogH2 = N3.frac (27197838416109237272598576672982742407108826222995229065585397913736965669472) (132148779249265671846673740650778678061431265709102022372409455282455552747985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P08LogH3 = N3.frac (1157212201048940254621960426792008390479345621185919) (7851871419013257118796279675080278008844237730690533) := rfl
  have hInt19 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7851871419013257118796279675080278008844237730690533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26429755849853134369334748130155735612286253141820404474481891056491110549597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132747056341072838304025 : Int) * (1157212201048940254621960426792008390479345621185919 : Int) * (26429755849853134369334748130155735612286253141820404474481891056491110549597 : Int) = (153616513251220580652765708565401358964514616234964918220701371449171023975 : Int) * 3366045422732426217955609 * 7851871419013257118796279675080278008844237730690533 := rfl
  have hBridge23 : ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH3) = N3.frac (153616513251220580652765708565401358964514616234964918220701371449171023975) (26429755849853134369334748130155735612286253141820404474481891056491110549597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26429755849853134369334748130155735612286253141820404474481891056491110549597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132148779249265671846673740650778678061431265709102022372409455282455552747985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26429755849853134369334748130155735612286253141820404474481891056491110549597 + (153616513251220580652765708565401358964514616234964918220701371449171023975 : Int) * 5) * (132148779249265671846673740650778678061431265709102022372409455282455552747985 : Int) = (27197838416109237272598576672982742407108826222995229065585397913736965669472 : Int) * 5 * 26429755849853134369334748130155735612286253141820404474481891056491110549597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH3)) = N3.frac (27197838416109237272598576672982742407108826222995229065585397913736965669472) (132148779249265671846673740650778678061431265709102022372409455282455552747985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132148779249265671846673740650778678061431265709102022372409455282455552747985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132148779249265671846673740650778678061431265709102022372409455282455552747985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27197838416109237272598576672982742407108826222995229065585397913736965669472 : Int) * 132148779249265671846673740650778678061431265709102022372409455282455552747985 = (27197838416109237272598576672982742407108826222995229065585397913736965669472 : Int) * 132148779249265671846673740650778678061431265709102022372409455282455552747985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH3)) = q11EdgeS000G000082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 2 3 q11EdgeS000G000082P08LogH3 q11EdgeS000G000082P08LogH2 q11EdgeS000G000082P08LogH3_exact hBridge32
theorem q11EdgeS000G000082P08LogH1_exact : hsum (q11EdgeS000G000082P08LogY ^ 2) 1 5 = q11EdgeS000G000082P08LogH1 := by
  have hBridge1 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt2 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge6 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge8 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P08LogH1 = N3.frac (30376672831826965778281294463993586922467300101649697527778905615275558176469514288145764946419058151) (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P08LogH2 = N3.frac (27197838416109237272598576672982742407108826222995229065585397913736965669472) (132148779249265671846673740650778678061431265709102022372409455282455552747985) := rfl
  have hInt19 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132148779249265671846673740650778678061431265709102022372409455282455552747985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132747056341072838304025 : Int) * (27197838416109237272598576672982742407108826222995229065585397913736965669472 : Int) * (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 : Int) = (722086597715729633331911164433384167153330860707470631109831403988509693091524748310253197839444960 : Int) * 3366045422732426217955609 * 132148779249265671846673740650778678061431265709102022372409455282455552747985 := rfl
  have hBridge23 : ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH2) = N3.frac (722086597715729633331911164433384167153330860707470631109831403988509693091524748310253197839444960) (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 + (722086597715729633331911164433384167153330860707470631109831403988509693091524748310253197839444960 : Int) * 3) * (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 : Int) = (30376672831826965778281294463993586922467300101649697527778905615275558176469514288145764946419058151 : Int) * 3 * 88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH2)) = N3.frac (30376672831826965778281294463993586922467300101649697527778905615275558176469514288145764946419058151) (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30376672831826965778281294463993586922467300101649697527778905615275558176469514288145764946419058151 : Int) * 88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 = (30376672831826965778281294463993586922467300101649697527778905615275558176469514288145764946419058151 : Int) * 88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH2)) = q11EdgeS000G000082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 1 4 q11EdgeS000G000082P08LogH2 q11EdgeS000G000082P08LogH1 q11EdgeS000G000082P08LogH2_exact hBridge32
theorem q11EdgeS000G000082P08LogH0_exact : hsum (q11EdgeS000G000082P08LogY ^ 2) 0 6 = q11EdgeS000G000082P08LogH0 := by
  have hBridge1 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt2 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge6 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge8 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P08LogH0 = N3.frac (303488466668923300144332654342506579279933080288001988597729723345569595552294590292099432613485519188868404828751188778872732) (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P08LogH1 = N3.frac (30376672831826965778281294463993586922467300101649697527778905615275558176469514288145764946419058151) (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573) := rfl
  have hInt19 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132747056341072838304025 : Int) * (30376672831826965778281294463993586922467300101649697527778905615275558176469514288145764946419058151 : Int) * (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 : Int) = (4032413899860870829463578480587719802727586399623756362073599670374883442302209054467999628845697601247635744683656692357775 : Int) * 3366045422732426217955609 * 88963758702333708434848149898680608265941907722826680690007222633861145450133968619506535245738839573 := rfl
  have hBridge23 : ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH1) = N3.frac (4032413899860870829463578480587719802727586399623756362073599670374883442302209054467999628845697601247635744683656692357775) (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 + (4032413899860870829463578480587719802727586399623756362073599670374883442302209054467999628845697601247635744683656692357775 : Int) * 1) * (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 : Int) = (303488466668923300144332654342506579279933080288001988597729723345569595552294590292099432613485519188868404828751188778872732 : Int) * 1 * 299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH1)) = N3.frac (303488466668923300144332654342506579279933080288001988597729723345569595552294590292099432613485519188868404828751188778872732) (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303488466668923300144332654342506579279933080288001988597729723345569595552294590292099432613485519188868404828751188778872732 : Int) * 299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 = (303488466668923300144332654342506579279933080288001988597729723345569595552294590292099432613485519188868404828751188778872732 : Int) * 299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P08LogY ^ 2) * q11EdgeS000G000082P08LogH1)) = q11EdgeS000G000082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 0 5 q11EdgeS000G000082P08LogH1 q11EdgeS000G000082P08LogH0 q11EdgeS000G000082P08LogH1_exact hBridge32
theorem q11EdgeS000G000082P08LogP0_exact : (q11EdgeS000G000082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P08LogP0 := by
  have hBridge1 : q11EdgeS000G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082P08LogP1_exact : (q11EdgeS000G000082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P08LogP1 := by
  have hBridge1 : q11EdgeS000G000082P08LogP1 = N3.frac (132747056341072838304025) (3366045422732426217955609) := rfl
  have hBridge2 : q11EdgeS000G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt4 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge8 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge10 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132747056341072838304025 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1 * 3366045422732426217955609 := rfl
  have hBridge15 : (q11EdgeS000G000082P08LogP0 * (q11EdgeS000G000082P08LogY ^ 2)) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132747056341072838304025 : Int) * 3366045422732426217955609 = (132747056341072838304025 : Int) * 3366045422732426217955609 := rfl
  have hBridge19 : (q11EdgeS000G000082P08LogP0 * (q11EdgeS000G000082P08LogY ^ 2)) = q11EdgeS000G000082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 0 q11EdgeS000G000082P08LogP0 q11EdgeS000G000082P08LogP1 q11EdgeS000G000082P08LogP0_exact hBridge19
theorem q11EdgeS000G000082P08LogP2_exact : (q11EdgeS000G000082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P08LogP2 := by
  have hBridge1 : q11EdgeS000G000082P08LogP2 = N3.frac (17621780967219966449177384429563583238331200625) (11330261787897917920340951912092753259515494560881) := rfl
  have hBridge2 : q11EdgeS000G000082P08LogP1 = N3.frac (132747056341072838304025) (3366045422732426217955609) := rfl
  have hBridge3 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt4 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge8 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge10 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge9.trans hBridge8
  have hInt11 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11330261787897917920340951912092753259515494560881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132747056341072838304025 : Int) * (132747056341072838304025 : Int) * (11330261787897917920340951912092753259515494560881 : Int) = (17621780967219966449177384429563583238331200625 : Int) * 3366045422732426217955609 * 3366045422732426217955609 := rfl
  have hBridge15 : (q11EdgeS000G000082P08LogP1 * (q11EdgeS000G000082P08LogY ^ 2)) = N3.frac (17621780967219966449177384429563583238331200625) (11330261787897917920340951912092753259515494560881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11330261787897917920340951912092753259515494560881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11330261787897917920340951912092753259515494560881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17621780967219966449177384429563583238331200625 : Int) * 11330261787897917920340951912092753259515494560881 = (17621780967219966449177384429563583238331200625 : Int) * 11330261787897917920340951912092753259515494560881 := rfl
  have hBridge19 : (q11EdgeS000G000082P08LogP1 * (q11EdgeS000G000082P08LogY ^ 2)) = q11EdgeS000G000082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 1 q11EdgeS000G000082P08LogP1 q11EdgeS000G000082P08LogP2 q11EdgeS000G000082P08LogP1_exact hBridge19
theorem q11EdgeS000G000082P08LogP3_exact : (q11EdgeS000G000082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P08LogP3 := by
  have hBridge1 : q11EdgeS000G000082P08LogP3 = N3.frac (2339239550885593901008632290449568612218829973659031375149767020015625) (38138175829513902408852450404265130753659816943463787120464489259005931529) := rfl
  have hBridge2 : q11EdgeS000G000082P08LogP2 = N3.frac (17621780967219966449177384429563583238331200625) (11330261787897917920340951912092753259515494560881) := rfl
  have hBridge3 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt4 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge8 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge10 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge9.trans hBridge8
  have hInt11 : (11330261787897917920340951912092753259515494560881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38138175829513902408852450404265130753659816943463787120464489259005931529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17621780967219966449177384429563583238331200625 : Int) * (132747056341072838304025 : Int) * (38138175829513902408852450404265130753659816943463787120464489259005931529 : Int) = (2339239550885593901008632290449568612218829973659031375149767020015625 : Int) * 11330261787897917920340951912092753259515494560881 * 3366045422732426217955609 := rfl
  have hBridge15 : (q11EdgeS000G000082P08LogP2 * (q11EdgeS000G000082P08LogY ^ 2)) = N3.frac (2339239550885593901008632290449568612218829973659031375149767020015625) (38138175829513902408852450404265130753659816943463787120464489259005931529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38138175829513902408852450404265130753659816943463787120464489259005931529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38138175829513902408852450404265130753659816943463787120464489259005931529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2339239550885593901008632290449568612218829973659031375149767020015625 : Int) * 38138175829513902408852450404265130753659816943463787120464489259005931529 = (2339239550885593901008632290449568612218829973659031375149767020015625 : Int) * 38138175829513902408852450404265130753659816943463787120464489259005931529 := rfl
  have hBridge19 : (q11EdgeS000G000082P08LogP2 * (q11EdgeS000G000082P08LogY ^ 2)) = q11EdgeS000G000082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 2 q11EdgeS000G000082P08LogP2 q11EdgeS000G000082P08LogP3 q11EdgeS000G000082P08LogP2_exact hBridge19
theorem q11EdgeS000G000082P08LogP4_exact : (q11EdgeS000G000082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P08LogP4 := by
  have hBridge1 : q11EdgeS000G000082P08LogP4 = N3.frac (310527164456675856264033596734215113298279401316921876347943989188028019135439941354000390625) (128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161) := rfl
  have hBridge2 : q11EdgeS000G000082P08LogP3 = N3.frac (2339239550885593901008632290449568612218829973659031375149767020015625) (38138175829513902408852450404265130753659816943463787120464489259005931529) := rfl
  have hBridge3 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt4 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge8 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge10 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge9.trans hBridge8
  have hInt11 : (38138175829513902408852450404265130753659816943463787120464489259005931529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2339239550885593901008632290449568612218829973659031375149767020015625 : Int) * (132747056341072838304025 : Int) * (128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161 : Int) = (310527164456675856264033596734215113298279401316921876347943989188028019135439941354000390625 : Int) * 38138175829513902408852450404265130753659816943463787120464489259005931529 * 3366045422732426217955609 := rfl
  have hBridge15 : (q11EdgeS000G000082P08LogP3 * (q11EdgeS000G000082P08LogY ^ 2)) = N3.frac (310527164456675856264033596734215113298279401316921876347943989188028019135439941354000390625) (128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310527164456675856264033596734215113298279401316921876347943989188028019135439941354000390625 : Int) * 128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161 = (310527164456675856264033596734215113298279401316921876347943989188028019135439941354000390625 : Int) * 128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161 := rfl
  have hBridge19 : (q11EdgeS000G000082P08LogP3 * (q11EdgeS000G000082P08LogY ^ 2)) = q11EdgeS000G000082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 3 q11EdgeS000G000082P08LogP3 q11EdgeS000G000082P08LogP4 q11EdgeS000G000082P08LogP3_exact hBridge19
theorem q11EdgeS000G000082P08LogP5_exact : (q11EdgeS000G000082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P08LogP5 := by
  have hBridge1 : q11EdgeS000G000082P08LogP5 = N3.frac (41221566995563940817068802167553164127212135032519347811798472993262055299827020902489231372133354053727312509765625) (432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049) := rfl
  have hBridge2 : q11EdgeS000G000082P08LogP4 = N3.frac (310527164456675856264033596734215113298279401316921876347943989188028019135439941354000390625) (128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161) := rfl
  have hBridge3 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt4 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge8 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge10 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge9.trans hBridge8
  have hInt11 : (128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310527164456675856264033596734215113298279401316921876347943989188028019135439941354000390625 : Int) * (132747056341072838304025 : Int) * (432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049 : Int) = (41221566995563940817068802167553164127212135032519347811798472993262055299827020902489231372133354053727312509765625 : Int) * 128374832182299723571209451513247630975385148229187129422809845070506703391246707964655895015496161 * 3366045422732426217955609 := rfl
  have hBridge15 : (q11EdgeS000G000082P08LogP4 * (q11EdgeS000G000082P08LogY ^ 2)) = N3.frac (41221566995563940817068802167553164127212135032519347811798472993262055299827020902489231372133354053727312509765625) (432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41221566995563940817068802167553164127212135032519347811798472993262055299827020902489231372133354053727312509765625 : Int) * 432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049 = (41221566995563940817068802167553164127212135032519347811798472993262055299827020902489231372133354053727312509765625 : Int) * 432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049 := rfl
  have hBridge19 : (q11EdgeS000G000082P08LogP4 * (q11EdgeS000G000082P08LogY ^ 2)) = q11EdgeS000G000082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 4 q11EdgeS000G000082P08LogP4 q11EdgeS000G000082P08LogP5 q11EdgeS000G000082P08LogP4_exact hBridge19
theorem q11EdgeS000G000082P08LogP6_exact : (q11EdgeS000G000082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P08LogP6 := by
  have hBridge1 : q11EdgeS000G000082P08LogP6 = N3.frac (5472041676427435057740631647957123564829472196779794332412554956491935463921509164657347827180776628449412311939779890753110619375244140625) (1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841) := rfl
  have hBridge2 : q11EdgeS000G000082P08LogP5 = N3.frac (41221566995563940817068802167553164127212135032519347811798472993262055299827020902489231372133354053727312509765625) (432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049) := rfl
  have hBridge3 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hInt4 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge8 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge10 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge9.trans hBridge8
  have hInt11 : (432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41221566995563940817068802167553164127212135032519347811798472993262055299827020902489231372133354053727312509765625 : Int) * (132747056341072838304025 : Int) * (1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841 : Int) = (5472041676427435057740631647957123564829472196779794332412554956491935463921509164657347827180776628449412311939779890753110619375244140625 : Int) * 432115516261273346774702851171600085825693353374283163399215185678491648066367072492974650771486034036970806759116207917049 * 3366045422732426217955609 := rfl
  have hBridge15 : (q11EdgeS000G000082P08LogP5 * (q11EdgeS000G000082P08LogY ^ 2)) = N3.frac (5472041676427435057740631647957123564829472196779794332412554956491935463921509164657347827180776628449412311939779890753110619375244140625) (1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5472041676427435057740631647957123564829472196779794332412554956491935463921509164657347827180776628449412311939779890753110619375244140625 : Int) * 1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841 = (5472041676427435057740631647957123564829472196779794332412554956491935463921509164657347827180776628449412311939779890753110619375244140625 : Int) * 1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841 := rfl
  have hBridge19 : (q11EdgeS000G000082P08LogP5 * (q11EdgeS000G000082P08LogY ^ 2)) = q11EdgeS000G000082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08LogY ^ 2) 5 q11EdgeS000G000082P08LogP5 q11EdgeS000G000082P08LogP6 q11EdgeS000G000082P08LogP5_exact hBridge19
def q11EdgeS000G000082P08LogPositive : QI := ⟨((39942974209 : Rat) / 137438953472), ((319543797095 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P08LogPositive_exact : logPos q11EdgeS000G000082P08LogArgument q11EdgeS000G000082P08LogK = q11EdgeS000G000082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082P08LogArgument q11EdgeS000G000082P08LogK q11EdgeS000G000082P08LogDown q11EdgeS000G000082P08LogUp q11EdgeS000G000082P08LogY q11EdgeS000G000082P08LogH0 q11EdgeS000G000082P08LogP6 q11EdgeS000G000082P08LogPositive
    q11EdgeS000G000082P08LogDown_exact q11EdgeS000G000082P08LogUp_exact q11EdgeS000G000082P08LogY_exact q11EdgeS000G000082P08LogH0_exact q11EdgeS000G000082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P08LogDown = N3.frac (735166933371) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082P08LogUp = N3.frac (183791733343) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G000082P08LogY = N3.frac (-364344694405) (1834678561147) := rfl
  have hBridge7 : q11EdgeS000G000082P08LogH0 = N3.frac (303488466668923300144332654342506579279933080288001988597729723345569595552294590292099432613485519188868404828751188778872732) (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957) := rfl
  have hBridge8 : q11EdgeS000G000082P08LogP6 = N3.frac (5472041676427435057740631647957123564829472196779794332412554956491935463921509164657347827180776628449412311939779890753110619375244140625) (1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735166933371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735166933370 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834678561147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834678561146 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364344694405 : Int) * 1 < (0 : Int) * 1834678561147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364344694404 rfl
  have hBridge16 : q11EdgeS000G000082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082P08LogY) = N3.frac (364344694405) (1834678561147) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364344694405) (1834678561147))
  have hInt18 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364344694405 : Int) * (303488466668923300144332654342506579279933080288001988597729723345569595552294590292099432613485519188868404828751188778872732 : Int) * (549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 : Int) = (-110574412643930888101470973339083055829449123086382413923672130529126748502160219696509647461434271970761022435091178233418850660927464460 : Int) * 1834678561147 * 299456052769062429314869075861918859477205493888378232235656123675194712109992381237631432984639821587620769084067532086514957 := rfl
  have hBridge22 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0) = N3.frac (-110574412643930888101470973339083055829449123086382413923672130529126748502160219696509647461434271970761022435091178233418850660927464460) (549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-110574412643930888101470973339083055829449123086382413923672130529126748502160219696509647461434271970761022435091178233418850660927464460 : Int) * (549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 : Int) = (-221148825287861776202941946678166111658898246172764827847344261058253497004320439393019294922868543941522044870182356466837701321854928920 : Int) * 1 * 549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) = N3.frac (-221148825287861776202941946678166111658898246172764827847344261058253497004320439393019294922868543941522044870182356466837701321854928920) (549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2668577496644441294381409569562779493258081211202962975855233430108456282379398868332457803104620887808189405075616867386508348800310163797908761775262399643627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364344694405 : Int) * (5472041676427435057740631647957123564829472196779794332412554956491935463921509164657347827180776628449412311939779890753110619375244140625 : Int) * (2668577496644441294381409569562779493258081211202962975855233430108456282379398868332457803104620887808189405075616867386508348800310163797908761775262399643627 : Int) = (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125 : Int) * 1834678561147 * 1454520455602918438096786894956555727529138287704763585321381636325892174547240876966901775547856487326476423266290532059236092304019929205036277841 := rfl
  have hBridge32 : ((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) = N3.frac (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125) (2668577496644441294381409569562779493258081211202962975855233430108456282379398868332457803104620887808189405075616867386508348800310163797908761775262399643627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834678561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364344694405 : Int) * (-364344694405 : Int) * (3366045422732426217955609 : Int) = (132747056341072838304025 : Int) * 1834678561147 * 1834678561147 := rfl
  have hBridge37 : (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) = N3.frac (132747056341072838304025) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082P08LogY ^ 2) = (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogY) := pow_two q11EdgeS000G000082P08LogY
  have hBridge39 : (q11EdgeS000G000082P08LogY ^ 2) = N3.frac (132747056341072838304025) (3366045422732426217955609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3366045422732426217955609 - (132747056341072838304025 : Int) * 1) * (3366045422732426217955609 : Int) = (3233298366391353379651584 : Int) * 1 * 3366045422732426217955609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2)) = N3.frac (3233298366391353379651584) (3366045422732426217955609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2668577496644441294381409569562779493258081211202962975855233430108456282379398868332457803104620887808189405075616867386508348800310163797908761775262399643627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3366045422732426217955609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2563336549833326773134227544514630491568313636111111609237074879954713540910653289426057206978973580783365217810559360985239243052677262153146892919445286551552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3233298366391353379651584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125 : Int) * 3366045422732426217955609 * (2563336549833326773134227544514630491568313636111111609237074879954713540910653289426057206978973580783365217810559360985239243052677262153146892919445286551552 : Int) = (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125 : Int) * 2668577496644441294381409569562779493258081211202962975855233430108456282379398868332457803104620887808189405075616867386508348800310163797908761775262399643627 * (3233298366391353379651584 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))) = N3.frac (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125) (2563336549833326773134227544514630491568313636111111609237074879954713540910653289426057206978973580783365217810559360985239243052677262153146892919445286551552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2563336549833326773134227544514630491568313636111111609237074879954713540910653289426057206978973580783365217810559360985239243052677262153146892919445286551552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1281668274916663386567113772257315245784156818055555804618537439977356770455326644713028603489486790391682608905279680492619621526338631076573446459722643275776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125 : Int) * (1281668274916663386567113772257315245784156818055555804618537439977356770455326644713028603489486790391682608905279680492619621526338631076573446459722643275776 : Int) = (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125 : Int) * 1 * 2563336549833326773134227544514630491568313636111111609237074879954713540910653289426057206978973580783365217810559360985239243052677262153146892919445286551552 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2)))) = N3.frac (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125) (1281668274916663386567113772257315245784156818055555804618537439977356770455326644713028603489486790391682608905279680492619621526338631076573446459722643275776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G000082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G000082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G000082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183791733343 : Int) * 1099511627776 - (735166933371 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G000082P08LogUp - q11EdgeS000G000082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735166933371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735166933371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735166933371 : Int) = (1 : Int) * 1099511627776 * (735166933371 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082P08LogUp - q11EdgeS000G000082P08LogDown) / q11EdgeS000G000082P08LogDown) = N3.frac (1) (735166933371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1281668274916663386567113772257315245784156818055555804618537439977356770455326644713028603489486790391682608905279680492619621526338631076573446459722643275776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10965384129842564529518640051534808213931119443364199661736375875361830147228905738100355829854498095573284542856281710881301206392008288099572819710960392470528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-221148825287861776202941946678166111658898246172764827847344261058253497004320439393019294922868543941522044870182356466837701321854928920 : Int) * 1281668274916663386567113772257315245784156818055555804618537439977356770455326644713028603489486790391682608905279680492619621526338631076573446459722643275776 - (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125 : Int) * 549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679) * (10965384129842564529518640051534808213931119443364199661736375875361830147228905738100355829854498095573284542856281710881301206392008288099572819710960392470528 : Int) = (-4413828014172169525908455482028441381814359198185743720067600972829116896980737412243190563578417112447883999307895439440787255985550323650652974779048438765065 : Int) * 549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 * 1281668274916663386567113772257315245784156818055555804618537439977356770455326644713028603489486790391682608905279680492619621526338631076573446459722643275776 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))))) = N3.frac (-4413828014172169525908455482028441381814359198185743720067600972829116896980737412243190563578417112447883999307895439440787255985550323650652974779048438765065) (10965384129842564529518640051534808213931119443364199661736375875361830147228905738100355829854498095573284542856281710881301206392008288099572819710960392470528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10965384129842564529518640051534808213931119443364199661736375875361830147228905738100355829854498095573284542856281710881301206392008288099572819710960392470528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5228702607079775109061546350257305247273978921587085562580287873917498658766224736261537470748185203348772307804241996231699565120700973558222207885246464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4413828014172169525908455482028441381814359198185743720067600972829116896980737412243190563578417112447883999307895439440787255985550323650652974779048438765065 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 10965384129842564529518640051534808213931119443364199661736375875361830147228905738100355829854498095573284542856281710881301206392008288099572819710960392470528) * (5228702607079775109061546350257305247273978921587085562580287873917498658766224736261537470748185203348772307804241996231699565120700973558222207885246464000000000000000000000 : Int) = (1519583263008581796243845332196268814677495941791884801417195060543779790031269847501934969677314073448078826487324440522578263052566783692809077970598198798251910104361323363 : Int) * 10965384129842564529518640051534808213931119443364199661736375875361830147228905738100355829854498095573284542856281710881301206392008288099572819710960392470528 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))))) + ((q11EdgeS000G000082P08LogK : Rat) * L2.lo)) = N3.frac (1519583263008581796243845332196268814677495941791884801417195060543779790031269847501934969677314073448078826487324440522578263052566783692809077970598198798251910104361323363) (5228702607079775109061546350257305247273978921587085562580287873917498658766224736261537470748185203348772307804241996231699565120700973558222207885246464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1281668274916663386567113772257315245784156818055555804618537439977356770455326644713028603489486790391682608905279680492619621526338631076573446459722643275776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-221148825287861776202941946678166111658898246172764827847344261058253497004320439393019294922868543941522044870182356466837701321854928920 : Int) * 1281668274916663386567113772257315245784156818055555804618537439977356770455326644713028603489486790391682608905279680492619621526338631076573446459722643275776 + (1993709352369377718270493967526609727770618253473178191121603322008322297449464159503488220631970813382967357795543637059406373919433598438282470703125 : Int) * 549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679) * (98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752 : Int) = (-39724451820518285468291930724599901437231334706996482445738967322735140483545002902971234508668568034707450732794085854453365196721371329263102613515935460604335 : Int) * 549405600021103562891620389115030881956102660171573277343428990013885715989023718410189916558558743622414861810250560850666516030454575679 * 1281668274916663386567113772257315245784156818055555804618537439977356770455326644713028603489486790391682608905279680492619621526338631076573446459722643275776 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))))) = N3.frac (-39724451820518285468291930724599901437231334706996482445738967322735140483545002902971234508668568034707450732794085854453365196721371329263102613515935460604335) (98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735166933371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39724451820518285468291930724599901437231334706996482445738967322735140483545002902971234508668568034707450732794085854453365196721371329263102613515935460604335 : Int) * 735166933371 + (1 : Int) * 98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752) * (98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752 : Int) = (-39724451820384045947050052156069492832007748458745801702880698367709643436925528429097917464584510218258427946077463893691373487342852822530839522739481089391023 : Int) * 98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752 * 735166933371 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))))) + ((q11EdgeS000G000082P08LogUp - q11EdgeS000G000082P08LogDown) / q11EdgeS000G000082P08LogDown)) = N3.frac (-39724451820384045947050052156069492832007748458745801702880698367709643436925528429097917464584510218258427946077463893691373487342852822530839522739481089391023) (98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (47058323463717975981553917152315747225465810294283770063222590865257487928896022626353837236733666830138950770238177966085296086086308762023999870967218176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39724451820384045947050052156069492832007748458745801702880698367709643436925528429097917464584510218258427946077463893691373487342852822530839522739481089391023 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752) * (47058323463717975981553917152315747225465810294283770063222590865257487928896022626353837236733666830138950770238177966085296086086308762023999870967218176000000000000000000000 : Int) = (13676249513545150645557446562914699802510267166746291259388042241682179594454600464355685905792603978754758793970200715042651092084768030985568262332556971713458282179848034693 : Int) * 98688457168583080765667760463813273925380074990277796955627382878256471325060151642903202468690482860159560885706535397931710857528074592896155377398643532234752 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))))) + ((q11EdgeS000G000082P08LogUp - q11EdgeS000G000082P08LogDown) / q11EdgeS000G000082P08LogDown)) + ((q11EdgeS000G000082P08LogK : Rat) * L2.hi)) = N3.frac (13676249513545150645557446562914699802510267166746291259388042241682179594454600464355685905792603978754758793970200715042651092084768030985568262332556971713458282179848034693) (47058323463717975981553917152315747225465810294283770063222590865257487928896022626353837236733666830138950770238177966085296086086308762023999870967218176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5228702607079775109061546350257305247273978921587085562580287873917498658766224736261537470748185203348772307804241996231699565120700973558222207885246464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319543793672 : Int) * 5228702607079775109061546350257305247273978921587085562580287873917498658766224736261537470748185203348772307804241996231699565120700973558222207885246464000000000000000000000 ≤ (1519583263008581796243845332196268814677495941791884801417195060543779790031269847501934969677314073448078826487324440522578263052566783692809077970598198798251910104361323363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2783153951188279328813993494080382461128668444329100377141446881841756760820459637345970269166909751531980019788914746461023322331316789830640683836028894147540687709628530688 rfl
  have hInt115 : (1519583263008581796243845332196268814677495941791884801417195060543779790031269847501934969677314073448078826487324440522578263052566783692809077970598198798251910104361323363 : Int) * 1099511627776 < ((319543793672 : Int)+1) * 5228702607079775109061546350257305247273978921587085562580287873917498658766224736261537470748185203348772307804241996231699565120700973558222207885246464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2445548655891495780247552856176922786145310477257985185438840992075741897945765098915567201581275451816792288015327249770676242789384183727581524049217569852459312290371469311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))))) + ((q11EdgeS000G000082P08LogK : Rat) * L2.lo))) = N3.frac (319543793672) 1099511627776 := root129_rdn_cert (319543793672 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (47058323463717975981553917152315747225465810294283770063222590865257487928896022626353837236733666830138950770238177966085296086086308762023999870967218176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319543797095 : Int)-1) * 47058323463717975981553917152315747225465810294283770063222590865257487928896022626353837236733666830138950770238177966085296086086308762023999870967218176000000000000000000000 < (13676249513545150645557446562914699802510267166746291259388042241682179594454600464355685905792603978754758793970200715042651092084768030985568262332556971713458282179848034693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34640558877974903968008551261209229150952871080996239577004665535044345956202134295882511253859914313382647786962965495271563500677218155002556251548923141833446209614950432767 rfl
  have hInt119 : (13676249513545150645557446562914699802510267166746291259388042241682179594454600464355685905792603978754758793970200715042651092084768030985568262332556971713458282179848034693 : Int) * 1099511627776 ≤ (319543797095 : Int) * 47058323463717975981553917152315747225465810294283770063222590865257487928896022626353837236733666830138950770238177966085296086086308762023999870967218176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12417764585743072013545365891106518074512939213287530486217925330213141972693888330471325982873752516756302983275212470813732585409090607021443619418295034166553790385049567232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))))) + ((q11EdgeS000G000082P08LogUp - q11EdgeS000G000082P08LogDown) / q11EdgeS000G000082P08LogDown)) + ((q11EdgeS000G000082P08LogK : Rat) * L2.hi))) = N3.frac (319543797095) 1099511627776 := root129_rup_cert (319543797095 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082P08LogPositive.lo = N3.frac (39942974209) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G000082P08LogPositive.hi = N3.frac (319543797095) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319543793672 : Int) * 137438953472 = (39942974209 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))))) + ((q11EdgeS000G000082P08LogK : Rat) * L2.lo))) = q11EdgeS000G000082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319543797095 : Int) * 1099511627776 = (319543797095 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082P08LogY * q11EdgeS000G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P08LogY) * q11EdgeS000G000082P08LogP6) / ((1 : Rat) - (q11EdgeS000G000082P08LogY ^ 2))))) + ((q11EdgeS000G000082P08LogUp - q11EdgeS000G000082P08LogDown) / q11EdgeS000G000082P08LogDown)) + ((q11EdgeS000G000082P08LogK : Rat) * L2.hi))) = q11EdgeS000G000082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082P08LogValue : QI := ⟨((39942974209 : Rat) / 137438953472), ((319543797095 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P08LogValue_exact : logI q11EdgeS000G000082P08LogArgument = q11EdgeS000G000082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082P08LogArgument q11EdgeS000G000082P08LogK q11EdgeS000G000082P08LogPositive q11EdgeS000G000082P08LogValue q11EdgeS000G000082P08LogK_exact q11EdgeS000G000082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P08LogArgument = N3.frac (53490450199109091759454225930974058847201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (53490450199109091759454225930974058847201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53490450199109091759454225930974058847200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P08LogPositive.lo = N3.frac (39942974209) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G000082P08LogPositive.hi = N3.frac (319543797095) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G000082P08LogValue.lo = N3.frac (39942974209) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G000082P08LogValue.hi = N3.frac (319543797095) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39942974209 : Int) * 137438953472 = (39942974209 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G000082P08LogPositive.lo = q11EdgeS000G000082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319543797095 : Int) * 1099511627776 = (319543797095 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G000082P08LogPositive.hi = q11EdgeS000G000082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082P08AtanMagnitude : Rat := ((33039994116423008057 : Rat) / 25091530000000000)
def q11EdgeS000G000082P08AtanReduced : Rat := ((25091530000000000 : Rat) / 33039994116423008057)
def q11EdgeS000G000082P08AtanRatio : Rat := ((25091530000000000 : Rat) / 33039994116423008057)
def q11EdgeS000G000082P08AtanDown : Rat := ((417500513 : Rat) / 549755813888)
def q11EdgeS000G000082P08AtanUp : Rat := ((835001027 : Rat) / 1099511627776)
def q11EdgeS000G000082P08AtanIndex : Nat := 0
theorem q11EdgeS000G000082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082P08AtanArgument = q11EdgeS000G000082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082P08AtanArgument = N3.frac (33039994116423008057) (25091530000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25091530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25091529999999999 rfl
  have hInt5 : (0 : Int) * 25091530000000000 ≤ (33039994116423008057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33039994116423008057 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082P08AtanMagnitude = N3.frac (33039994116423008057) (25091530000000000) := rfl
  have hInt8 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33039994116423008057 : Int) * 25091530000000000 = (33039994116423008057 : Int) * 25091530000000000 := rfl
  have hBridge11 : q11EdgeS000G000082P08AtanArgument = q11EdgeS000G000082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082P08AtanMagnitude = q11EdgeS000G000082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G000082P08AtanMagnitude = N3.frac (33039994116423008057) (25091530000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25091530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25091529999999999 rfl
  have hInt5 : (1 : Int) * 25091530000000000 < (33039994116423008057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33014902586423008056 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25091530000000000 * (33039994116423008057 : Int) = (25091530000000000 : Int) * 1 * (33039994116423008057 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082P08AtanMagnitude) = N3.frac (25091530000000000) (33039994116423008057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082P08AtanReduced = N3.frac (25091530000000000) (33039994116423008057) := rfl
  have hInt14 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25091530000000000 : Int) * 33039994116423008057 = (25091530000000000 : Int) * 33039994116423008057 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082P08AtanMagnitude) = q11EdgeS000G000082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082P08AtanIndex_exact : atIdx q11EdgeS000G000082P08AtanReduced = q11EdgeS000G000082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G000082P08AtanReduced = N3.frac (25091530000000000) (33039994116423008057) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (33039994116423008057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33039994116423008056 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25091530000000000 : Int) * 8 < (1 : Int) * 33039994116423008057 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32839261876423008056 rfl
  have hBridge13 : q11EdgeS000G000082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082P08AtanIndex]
theorem q11EdgeS000G000082P08AtanRatio_exact : (q11EdgeS000G000082P08AtanReduced - (q11EdgeS000G000082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082P08AtanReduced * ((q11EdgeS000G000082P08AtanIndex : Rat) / 4)) = q11EdgeS000G000082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G000082P08AtanReduced = N3.frac (25091530000000000) (33039994116423008057) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25091530000000000 : Int) * 1 - (0 : Int) * 33039994116423008057) * (33039994116423008057 : Int) = (25091530000000000 : Int) * 33039994116423008057 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082P08AtanReduced - ((q11EdgeS000G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (25091530000000000) (33039994116423008057) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25091530000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 33039994116423008057 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082P08AtanReduced * ((q11EdgeS000G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082P08AtanReduced * ((q11EdgeS000G000082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25091530000000000 : Int) * 1 * (33039994116423008057 : Int) = (25091530000000000 : Int) * 33039994116423008057 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P08AtanReduced - ((q11EdgeS000G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P08AtanReduced * ((q11EdgeS000G000082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25091530000000000) (33039994116423008057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082P08AtanRatio = N3.frac (25091530000000000) (33039994116423008057) := rfl
  have hInt35 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (33039994116423008057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25091530000000000 : Int) * 33039994116423008057 = (25091530000000000 : Int) * 33039994116423008057 := rfl
  have hBridge38 : ((q11EdgeS000G000082P08AtanReduced - ((q11EdgeS000G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P08AtanReduced * ((q11EdgeS000G000082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082P08AtanDown_exact : rdn q11EdgeS000G000082P08AtanRatio = q11EdgeS000G000082P08AtanDown := by
  have hBridge1 : q11EdgeS000G000082P08AtanRatio = N3.frac (25091530000000000) (33039994116423008057) := rfl
  have hInt2 : 0 < (33039994116423008057 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (835001026 : Int) * 33039994116423008057 ≤ (25091530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7443162102398733518 rfl
  have hInt4 : (25091530000000000 : Int) * 1099511627776 < ((835001026 : Int)+1) * 33039994116423008057 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25596832014024274538 rfl
  have hBridge5 : (rdn q11EdgeS000G000082P08AtanRatio) = N3.frac (835001026) 1099511627776 := root129_rdn_cert (835001026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (835001026 : Int) * 549755813888 = (417500513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082P08AtanRatio) = q11EdgeS000G000082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082P08AtanUp_exact : rup q11EdgeS000G000082P08AtanRatio = q11EdgeS000G000082P08AtanUp := by
  have hBridge1 : q11EdgeS000G000082P08AtanRatio = N3.frac (25091530000000000) (33039994116423008057) := rfl
  have hInt2 : 0 < (33039994116423008057 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((835001027 : Int)-1) * 33039994116423008057 < (25091530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7443162102398733517 rfl
  have hInt4 : (25091530000000000 : Int) * 1099511627776 ≤ (835001027 : Int) * 33039994116423008057 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25596832014024274539 rfl
  have hBridge5 : (rup q11EdgeS000G000082P08AtanRatio) = N3.frac (835001027) 1099511627776 := root129_rup_cert (835001027 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P08AtanUp = N3.frac (835001027) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (835001027 : Int) * 1099511627776 = (835001027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082P08AtanRatio) = q11EdgeS000G000082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082P08AtanH0 : Rat := ((8737787214324309835868155575883207641575585548670388382358362730926471715472102794215831079549615982885749822701782814597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G000082P08AtanH1 : Rat := ((9636969424949895189287682993944969706413946340949184103737192713215929065954502645933777953684027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G000082P08AtanH2 : Rat := ((19131632991994451391377769000513082655278627651388390719101185495941778437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G000082P08AtanH3 : Rat := ((9043037324552879021330476260859607321365156319935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G000082P08AtanH4 : Rat := ((3324544435180125033073463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G000082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P08AtanP1 : Rat := ((174306678355263169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G000082P08AtanP2 : Rat := ((30382818119245169734497083247922561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G000082P08AtanP3 : Rat := ((5295928105437729652159987469455154425076139687455809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G000082P08AtanP4 : Rat := ((923115636867132593064076908713979281210950670421302790244722252798721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G000082P08AtanP5 : Rat := ((160905220400113196189395844049574363318160622626354642476234937288903573212930741606849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G000082P08AtanP6 : Rat := ((28046854497965260559723510440250866336435216613978611025162059070336339118847896168615518278391327844481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G000082P08AtanH6_exact : hsum (-q11EdgeS000G000082P08AtanDown ^ 2) 6 0 = q11EdgeS000G000082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge8 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (-174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082P08AtanH5_exact : hsum (-q11EdgeS000G000082P08AtanDown ^ 2) 5 1 = q11EdgeS000G000082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge8 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (-174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-174306678355263169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH6)) = q11EdgeS000G000082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P08AtanDown ^ 2) 5 0 q11EdgeS000G000082P08AtanH6 q11EdgeS000G000082P08AtanH5 q11EdgeS000G000082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee6c0b968b9ea80c : q11EdgeS000G000082P08AtanH4 = N3.frac (3324544435180125033073463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanH4_exact : hsum (-q11EdgeS000G000082P08AtanDown ^ 2) 4 2 = q11EdgeS000G000082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge8 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (-174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P08AtanH4 = N3.frac (3324544435180125033073463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ee6c0b968b9ea80c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-174306678355263169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-174306678355263169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH5) = N3.frac (-174306678355263169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-174306678355263169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324544435180125033073463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH5)) = N3.frac (3324544435180125033073463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324544435180125033073463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324544435180125033073463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH5)) = q11EdgeS000G000082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P08AtanDown ^ 2) 4 1 q11EdgeS000G000082P08AtanH5 q11EdgeS000G000082P08AtanH4 q11EdgeS000G000082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_32f1168ad6caa8b5 : q11EdgeS000G000082P08AtanH3 = N3.frac (9043037324552879021330476260859607321365156319935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanH3_exact : hsum (-q11EdgeS000G000082P08AtanDown ^ 2) 3 3 = q11EdgeS000G000082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge8 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (-174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P08AtanH3 = N3.frac (9043037324552879021330476260859607321365156319935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32f1168ad6caa8b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P08AtanH4 = N3.frac (3324544435180125033073463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ee6c0b968b9ea80c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-174306678355263169 : Int) * (3324544435180125033073463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-579490297540722117663081770551822275184247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH4) = N3.frac (-579490297540722117663081770551822275184247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-579490297540722117663081770551822275184247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043037324552879021330476260859607321365156319935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH4)) = N3.frac (9043037324552879021330476260859607321365156319935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043037324552879021330476260859607321365156319935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043037324552879021330476260859607321365156319935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH4)) = q11EdgeS000G000082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P08AtanDown ^ 2) 3 2 q11EdgeS000G000082P08AtanH4 q11EdgeS000G000082P08AtanH3 q11EdgeS000G000082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cf6209ace36e76a7 : q11EdgeS000G000082P08AtanH2 = N3.frac (19131632991994451391377769000513082655278627651388390719101185495941778437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanH2_exact : hsum (-q11EdgeS000G000082P08AtanDown ^ 2) 2 4 = q11EdgeS000G000082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge8 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (-174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P08AtanH2 = N3.frac (19131632991994451391377769000513082655278627651388390719101185495941778437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cf6209ace36e76a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P08AtanH3 = N3.frac (9043037324552879021330476260859607321365156319935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32f1168ad6caa8b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-174306678355263169 : Int) * (9043037324552879021330476260859607321365156319935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1576261798285478274849943766379783169283893584162361866330485974015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH3) = N3.frac (-1576261798285478274849943766379783169283893584162361866330485974015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1576261798285478274849943766379783169283893584162361866330485974015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131632991994451391377769000513082655278627651388390719101185495941778437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH3)) = N3.frac (19131632991994451391377769000513082655278627651388390719101185495941778437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131632991994451391377769000513082655278627651388390719101185495941778437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131632991994451391377769000513082655278627651388390719101185495941778437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH3)) = q11EdgeS000G000082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P08AtanDown ^ 2) 2 3 q11EdgeS000G000082P08AtanH3 q11EdgeS000G000082P08AtanH2 q11EdgeS000G000082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e49ed7cd2d45ca6c : q11EdgeS000G000082P08AtanH1 = N3.frac (9636969424949895189287682993944969706413946340949184103737192713215929065954502645933777953684027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanH1_exact : hsum (-q11EdgeS000G000082P08AtanDown ^ 2) 1 5 = q11EdgeS000G000082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge8 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (-174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P08AtanH1 = N3.frac (9636969424949895189287682993944969706413946340949184103737192713215929065954502645933777953684027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e49ed7cd2d45ca6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P08AtanH2 = N3.frac (19131632991994451391377769000513082655278627651388390719101185495941778437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cf6209ace36e76a7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-174306678355263169 : Int) * (19131632991994451391377769000513082655278627651388390719101185495941778437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3334771398346517981344437189248141224453277120385672311415825726337469871710615133024486853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH2) = N3.frac (-3334771398346517981344437189248141224453277120385672311415825726337469871710615133024486853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3334771398346517981344437189248141224453277120385672311415825726337469871710615133024486853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636969424949895189287682993944969706413946340949184103737192713215929065954502645933777953684027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH2)) = N3.frac (9636969424949895189287682993944969706413946340949184103737192713215929065954502645933777953684027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636969424949895189287682993944969706413946340949184103737192713215929065954502645933777953684027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636969424949895189287682993944969706413946340949184103737192713215929065954502645933777953684027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH2)) = q11EdgeS000G000082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P08AtanDown ^ 2) 1 4 q11EdgeS000G000082P08AtanH2 q11EdgeS000G000082P08AtanH1 q11EdgeS000G000082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d53a200e5d5c157 : q11EdgeS000G000082P08AtanH0 = N3.frac (8737787214324309835868155575883207641575585548670388382358362730926471715472102794215831079549615982885749822701782814597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanH0_exact : hsum (-q11EdgeS000G000082P08AtanDown ^ 2) 0 6 = q11EdgeS000G000082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge8 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (-174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P08AtanH0 = N3.frac (8737787214324309835868155575883207641575585548670388382358362730926471715472102794215831079549615982885749822701782814597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4d53a200e5d5c157
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P08AtanH1 = N3.frac (9636969424949895189287682993944969706413946340949184103737192713215929065954502645933777953684027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e49ed7cd2d45ca6c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-174306678355263169 : Int) * (9636969424949895189287682993944969706413946340949184103737192713215929065954502645933777953684027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1679788129874246844356724640155838897431948029070725850814399059544575118630971396605133662909619528000428656701563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH1) = N3.frac (-1679788129874246844356724640155838897431948029070725850814399059544575118630971396605133662909619528000428656701563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1679788129874246844356724640155838897431948029070725850814399059544575118630971396605133662909619528000428656701563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737787214324309835868155575883207641575585548670388382358362730926471715472102794215831079549615982885749822701782814597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH1)) = N3.frac (8737787214324309835868155575883207641575585548670388382358362730926471715472102794215831079549615982885749822701782814597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737787214324309835868155575883207641575585548670388382358362730926471715472102794215831079549615982885749822701782814597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737787214324309835868155575883207641575585548670388382358362730926471715472102794215831079549615982885749822701782814597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P08AtanDown ^ 2)) * q11EdgeS000G000082P08AtanH1)) = q11EdgeS000G000082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P08AtanDown ^ 2) 0 5 q11EdgeS000G000082P08AtanH1 q11EdgeS000G000082P08AtanH0 q11EdgeS000G000082P08AtanH1_exact hBridge33
theorem q11EdgeS000G000082P08AtanP0_exact : (q11EdgeS000G000082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fea96644a0ca3a9a : q11EdgeS000G000082P08AtanP1 = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanP1_exact : (q11EdgeS000G000082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G000082P08AtanP1 = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fea96644a0ca3a9a
  have hBridge2 : q11EdgeS000G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge10 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (174306678355263169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P08AtanP0 * (q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174306678355263169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (174306678355263169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P08AtanP0 * (q11EdgeS000G000082P08AtanDown ^ 2)) = q11EdgeS000G000082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08AtanDown ^ 2) 0 q11EdgeS000G000082P08AtanP0 q11EdgeS000G000082P08AtanP1 q11EdgeS000G000082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ca92b061ba386a2 : q11EdgeS000G000082P08AtanP2 = N3.frac (30382818119245169734497083247922561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanP2_exact : (q11EdgeS000G000082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G000082P08AtanP2 = N3.frac (30382818119245169734497083247922561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ca92b061ba386a2
  have hBridge2 : q11EdgeS000G000082P08AtanP1 = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fea96644a0ca3a9a
  have hBridge3 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge10 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174306678355263169 : Int) * (174306678355263169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (30382818119245169734497083247922561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P08AtanP1 * (q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (30382818119245169734497083247922561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30382818119245169734497083247922561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (30382818119245169734497083247922561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P08AtanP1 * (q11EdgeS000G000082P08AtanDown ^ 2)) = q11EdgeS000G000082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08AtanDown ^ 2) 1 q11EdgeS000G000082P08AtanP1 q11EdgeS000G000082P08AtanP2 q11EdgeS000G000082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_600e105561461dc4 : q11EdgeS000G000082P08AtanP3 = N3.frac (5295928105437729652159987469455154425076139687455809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanP3_exact : (q11EdgeS000G000082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G000082P08AtanP3 = N3.frac (5295928105437729652159987469455154425076139687455809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_600e105561461dc4
  have hBridge2 : q11EdgeS000G000082P08AtanP2 = N3.frac (30382818119245169734497083247922561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ca92b061ba386a2
  have hBridge3 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge10 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30382818119245169734497083247922561 : Int) * (174306678355263169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5295928105437729652159987469455154425076139687455809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P08AtanP2 * (q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (5295928105437729652159987469455154425076139687455809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5295928105437729652159987469455154425076139687455809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5295928105437729652159987469455154425076139687455809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P08AtanP2 * (q11EdgeS000G000082P08AtanDown ^ 2)) = q11EdgeS000G000082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08AtanDown ^ 2) 2 q11EdgeS000G000082P08AtanP2 q11EdgeS000G000082P08AtanP3 q11EdgeS000G000082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5cb7bceb499ed02 : q11EdgeS000G000082P08AtanP4 = N3.frac (923115636867132593064076908713979281210950670421302790244722252798721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanP4_exact : (q11EdgeS000G000082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G000082P08AtanP4 = N3.frac (923115636867132593064076908713979281210950670421302790244722252798721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d5cb7bceb499ed02
  have hBridge2 : q11EdgeS000G000082P08AtanP3 = N3.frac (5295928105437729652159987469455154425076139687455809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_600e105561461dc4
  have hBridge3 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge10 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5295928105437729652159987469455154425076139687455809 : Int) * (174306678355263169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (923115636867132593064076908713979281210950670421302790244722252798721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P08AtanP3 * (q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (923115636867132593064076908713979281210950670421302790244722252798721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (923115636867132593064076908713979281210950670421302790244722252798721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (923115636867132593064076908713979281210950670421302790244722252798721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P08AtanP3 * (q11EdgeS000G000082P08AtanDown ^ 2)) = q11EdgeS000G000082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08AtanDown ^ 2) 3 q11EdgeS000G000082P08AtanP3 q11EdgeS000G000082P08AtanP4 q11EdgeS000G000082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7fdd7a214f3f2d16 : q11EdgeS000G000082P08AtanP5 = N3.frac (160905220400113196189395844049574363318160622626354642476234937288903573212930741606849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanP5_exact : (q11EdgeS000G000082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G000082P08AtanP5 = N3.frac (160905220400113196189395844049574363318160622626354642476234937288903573212930741606849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7fdd7a214f3f2d16
  have hBridge2 : q11EdgeS000G000082P08AtanP4 = N3.frac (923115636867132593064076908713979281210950670421302790244722252798721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d5cb7bceb499ed02
  have hBridge3 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge10 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (923115636867132593064076908713979281210950670421302790244722252798721 : Int) * (174306678355263169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (160905220400113196189395844049574363318160622626354642476234937288903573212930741606849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P08AtanP4 * (q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (160905220400113196189395844049574363318160622626354642476234937288903573212930741606849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160905220400113196189395844049574363318160622626354642476234937288903573212930741606849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (160905220400113196189395844049574363318160622626354642476234937288903573212930741606849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P08AtanP4 * (q11EdgeS000G000082P08AtanDown ^ 2)) = q11EdgeS000G000082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08AtanDown ^ 2) 4 q11EdgeS000G000082P08AtanP4 q11EdgeS000G000082P08AtanP5 q11EdgeS000G000082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_85f0d5b63d32fde8 : q11EdgeS000G000082P08AtanP6 = N3.frac (28046854497965260559723510440250866336435216613978611025162059070336339118847896168615518278391327844481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanP6_exact : (q11EdgeS000G000082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G000082P08AtanP6 = N3.frac (28046854497965260559723510440250866336435216613978611025162059070336339118847896168615518278391327844481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_85f0d5b63d32fde8
  have hBridge2 : q11EdgeS000G000082P08AtanP5 = N3.frac (160905220400113196189395844049574363318160622626354642476234937288903573212930741606849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7fdd7a214f3f2d16
  have hBridge3 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417500513 : Int) * (417500513 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174306678355263169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P08AtanDown ^ 2) = (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanDown) := pow_two q11EdgeS000G000082P08AtanDown
  have hBridge10 : (q11EdgeS000G000082P08AtanDown ^ 2) = N3.frac (174306678355263169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160905220400113196189395844049574363318160622626354642476234937288903573212930741606849 : Int) * (174306678355263169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (28046854497965260559723510440250866336435216613978611025162059070336339118847896168615518278391327844481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P08AtanP5 * (q11EdgeS000G000082P08AtanDown ^ 2)) = N3.frac (28046854497965260559723510440250866336435216613978611025162059070336339118847896168615518278391327844481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28046854497965260559723510440250866336435216613978611025162059070336339118847896168615518278391327844481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (28046854497965260559723510440250866336435216613978611025162059070336339118847896168615518278391327844481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P08AtanP5 * (q11EdgeS000G000082P08AtanDown ^ 2)) = q11EdgeS000G000082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P08AtanDown ^ 2) 5 q11EdgeS000G000082P08AtanP5 q11EdgeS000G000082P08AtanP6 q11EdgeS000G000082P08AtanP5_exact hBridge19
def q11EdgeS000G000082P08AtanSeries : QI := ⟨((14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Rat) / (45045 * 2 ^ 507)), ((14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G000082P08AtanShifted : QI := ⟨((14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Rat) / (45045 * 2 ^ 507)), ((14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G000082P08AtanPositive : QI := ⟨((565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971 : Rat) / (859165191650390625 * 2 ^ 507)), ((565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G000082P08AtanValue : QI := ⟨((53946057041 : Rat) / 34359738368), ((863136912657 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_65722aabe05d5519 : q11EdgeS000G000082P08AtanSeries.lo = N3.frac (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e86d16c8c05fe676 : q11EdgeS000G000082P08AtanSeries.hi = N3.frac (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanSeries_exact : atser q11EdgeS000G000082P08AtanRatio = q11EdgeS000G000082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082P08AtanRatio q11EdgeS000G000082P08AtanDown q11EdgeS000G000082P08AtanUp q11EdgeS000G000082P08AtanH0 q11EdgeS000G000082P08AtanP6 q11EdgeS000G000082P08AtanSeries
    q11EdgeS000G000082P08AtanDown_exact q11EdgeS000G000082P08AtanUp_exact q11EdgeS000G000082P08AtanH0_exact q11EdgeS000G000082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P08AtanDown = N3.frac (417500513) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G000082P08AtanUp = N3.frac (835001027) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P08AtanH0 = N3.frac (8737787214324309835868155575883207641575585548670388382358362730926471715472102794215831079549615982885749822701782814597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4d53a200e5d5c157
  have hBridge7 : q11EdgeS000G000082P08AtanP6 = N3.frac (28046854497965260559723510440250866336435216613978611025162059070336339118847896168615518278391327844481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_85f0d5b63d32fde8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (417500513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417500513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (417500513 : Int) * (8737787214324309835868155575883207641575585548670388382358362730926471715472102794215831079549615982885749822701782814597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (3648030644465240304845900753295049618443327094845273617543856590001882906489592953773842908433308481807799771367653371108831388261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanH0) = N3.frac (3648030644465240304845900753295049618443327094845273617543856590001882906489592953773842908433308481807799771367653371108831388261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (417500513 : Int) * (28046854497965260559723510440250866336435216613978611025162059070336339118847896168615518278391327844481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11709576140936853739863232746965592544156133527602193074032615570001724664660964619367713380989256189822001718753 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanP6) = N3.frac (11709576140936853739863232746965592544156133527602193074032615570001724664660964619367713380989256189822001718753) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11709576140936853739863232746965592544156133527602193074032615570001724664660964619367713380989256189822001718753 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11709576140936853739863232746965592544156133527602193074032615570001724664660964619367713380989256189822001718753 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanP6) / (13 : Rat)) = N3.frac (11709576140936853739863232746965592544156133527602193074032615570001724664660964619367713380989256189822001718753) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((3648030644465240304845900753295049618443327094845273617543856590001882906489592953773842908433308481807799771367653371108831388261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11709576140936853739863232746965592544156133527602193074032615570001724664660964619367713380989256189822001718753 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanH0) - ((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanP6) / (13 : Rat))) = N3.frac (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((3648030644465240304845900753295049618443327094845273617543856590001882906489592953773842908433308481807799771367653371108831388261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11709576140936853739863232746965592544156133527602193074032615570001724664660964619367713380989256189822001718753 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (14333144919728129679853988298312984701158205040098761065684416481673992054240487993505735295759685409365801805217369487894769603202567691286399218719928937 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanH0) + ((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanP6) / (13 : Rat))) = N3.frac (14333144919728129679853988298312984701158205040098761065684416481673992054240487993505735295759685409365801805217369487894769603202567691286399218719928937) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((835001027 : Int) * 549755813888 - (417500513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G000082P08AtanUp - q11EdgeS000G000082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14333144919728129679853988298312984701158205040098761065684416481673992054240487993505735295759685409365801805217369487894769603202567691286399218719928937 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanH0) + ((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P08AtanUp - q11EdgeS000G000082P08AtanDown)) = N3.frac (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082P08AtanSeries.lo = N3.frac (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65722aabe05d5519
  have hBridge52 : q11EdgeS000G000082P08AtanSeries.hi = N3.frac (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e86d16c8c05fe676
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanH0) - ((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanP6) / (13 : Rat))) = q11EdgeS000G000082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanH0) + ((q11EdgeS000G000082P08AtanDown * q11EdgeS000G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P08AtanUp - q11EdgeS000G000082P08AtanDown)) = q11EdgeS000G000082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_207e9da46a66d31d : q11EdgeS000G000082P08AtanShifted.lo = N3.frac (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d450e2e8b9c4858c : q11EdgeS000G000082P08AtanShifted.hi = N3.frac (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanShifted_exact : atanS q11EdgeS000G000082P08AtanReduced = q11EdgeS000G000082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082P08AtanReduced q11EdgeS000G000082P08AtanRatio q11EdgeS000G000082P08AtanIndex q11EdgeS000G000082P08AtanSeries q11EdgeS000G000082P08AtanShifted
    q11EdgeS000G000082P08AtanIndex_exact q11EdgeS000G000082P08AtanRatio_exact q11EdgeS000G000082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P08AtanSeries.lo = N3.frac (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65722aabe05d5519
  have hBridge5 : q11EdgeS000G000082P08AtanSeries.hi = N3.frac (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e86d16c8c05fe676
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082P08AtanSeries.lo) = N3.frac (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082P08AtanSeries.hi) = N3.frac (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082P08AtanShifted.lo = N3.frac (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_207e9da46a66d31d
  have hBridge17 : q11EdgeS000G000082P08AtanShifted.hi = N3.frac (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d450e2e8b9c4858c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082P08AtanSeries.lo) = q11EdgeS000G000082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082P08AtanSeries.hi) = q11EdgeS000G000082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3a3245f5d674e793 : q11EdgeS000G000082P08AtanPositive.lo = N3.frac (565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81b875b93498ecca : q11EdgeS000G000082P08AtanPositive.hi = N3.frac (565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P08AtanPositive_exact : atanP q11EdgeS000G000082P08AtanMagnitude = q11EdgeS000G000082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082P08AtanMagnitude q11EdgeS000G000082P08AtanReduced q11EdgeS000G000082P08AtanShifted q11EdgeS000G000082P08AtanPositive
    q11EdgeS000G000082P08AtanReduced_exact q11EdgeS000G000082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P08AtanMagnitude = N3.frac (33039994116423008057) (25091530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25091530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25091529999999999 rfl
  have hInt7 : (1 : Int) * 25091530000000000 < (33039994116423008057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33014902586423008056 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082P08AtanShifted.lo = N3.frac (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_207e9da46a66d31d
  have hBridge24 : q11EdgeS000G000082P08AtanShifted.hi = N3.frac (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d450e2e8b9c4858c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (14333144936893554905560027124312013902334129874381671629202925452676277850911004347892495837546695713625444852201549677392299062226670970641079493576110697 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P08AtanShifted.hi) = N3.frac (565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (14333144919728129679853988298312984701077057677442068669267164278737520497909485988159452097756639383465689853291269003082551349472312145890932746808970647 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P08AtanShifted.lo) = N3.frac (565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082P08AtanPositive.lo = N3.frac (565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a3245f5d674e793
  have hBridge46 : q11EdgeS000G000082P08AtanPositive.hi = N3.frac (565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81b875b93498ecca
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P08AtanShifted.hi) = q11EdgeS000G000082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P08AtanShifted.lo) = q11EdgeS000G000082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082P08AtanValue_exact : atanI q11EdgeS000G000082P08AtanArgument = q11EdgeS000G000082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082P08AtanArgument q11EdgeS000G000082P08AtanMagnitude q11EdgeS000G000082P08AtanPositive q11EdgeS000G000082P08AtanValue
    q11EdgeS000G000082P08AtanMagnitude_exact q11EdgeS000G000082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P08AtanArgument = N3.frac (33039994116423008057) (25091530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25091530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25091529999999999 rfl
  have hInt7 : (0 : Int) * 25091530000000000 ≤ (33039994116423008057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33039994116423008057 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P08AtanPositive.lo = N3.frac (565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a3245f5d674e793
  have hBridge10 : q11EdgeS000G000082P08AtanPositive.hi = N3.frac (565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81b875b93498ecca
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1726273825312 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 123267979069664629747459316470779437000200803696323702795292725886684676074382870331871270708745319017059393517699628040196996753193249611245078428478545742201263275114496 rfl
  have hInt13 : (565189824437952852544018551188343010157915875853700338792174500516667817678556577892134153694502050670420091484547622893671056684994323943146738980084438663609708733694971 : Int) * 1099511627776 < ((1726273825312 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236717079359734077612755844402265494180459940844715978460261130743906991061966166105425851627241870335630281009951600960316165651859014866506834474996654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G000082P08AtanPositive.lo) = N3.frac (1726273825312) 1099511627776 := root129_rdn_cert (1726273825312 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1726273825314 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 123267981048703417591192529985183438104679569241806999521932227723222492971224428599799578456138508506126059102243558411093359130371006312717490237818687210190240871350271 rfl
  have hInt17 : (565189824438280257049177432604337946603981651063677357022600504762252402173262873450153846415479474112077702794296373703149458436553218340879677158953250478285150427118597 : Int) * 1099511627776 ≤ (1726273825314 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236717077380695289769022630887861493075981175299232681733621628907369174165124607837497543879848680846563615425407670589419803274681258165034422665656512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G000082P08AtanPositive.hi) = N3.frac (1726273825314) 1099511627776 := root129_rup_cert (1726273825314 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082P08AtanValue.lo = N3.frac (53946057041) (34359738368) := rfl
  have hBridge20 : q11EdgeS000G000082P08AtanValue.hi = N3.frac (863136912657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726273825312 : Int) * 34359738368 = (53946057041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082P08AtanPositive.lo) = q11EdgeS000G000082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726273825314 : Int) * 549755813888 = (863136912657 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082P08AtanPositive.hi) = q11EdgeS000G000082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082P08 : EV := ⟨⟨((-1085198651943 : Rat) / 1099511627776), ((-1085198649963 : Rat) / 1099511627776)⟩, ⟨((39942974209 : Rat) / 274877906944), ((319543797095 : Rat) / 2199023255552)⟩, ⟨((53946057041 : Rat) / 34359738368), ((863136912657 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G000082P08AtU_exact : edge q11EdgeS000G000082P08U q11EdgeS000G000082Y = q11EdgeS000G000082P08 := by
  refine q11Edge082_exact q11EdgeS000G000082P08U q11EdgeS000G000082Y q11EdgeS000G000082P08LogArgument q11EdgeS000G000082P08AtanArgument q11EdgeS000G000082P08LogValue q11EdgeS000G000082P08AtanValue q11EdgeS000G000082P08
    q11EdgeS000G000082P08LogArgument_exact q11EdgeS000G000082P08AtanArgument_exact q11EdgeS000G000082P08LogValue_exact q11EdgeS000G000082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P08U = N3.frac (231279958814961056399) (200000029413683005000) := rfl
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
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (231279958814961056399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231279958814961056399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082P08LogValue.lo = N3.frac (39942974209) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G000082P08LogValue.hi = N3.frac (319543797095) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39942974209 : Int) * (274877906944 : Int) = (39942974209 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.lo) = N3.frac (39942974209) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319543797095 : Int) * (2199023255552 : Int) = (319543797095 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.hi) = N3.frac (319543797095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082P08AtanValue.lo = N3.frac (53946057041) (34359738368) := rfl
  have hBridge37 : q11EdgeS000G000082P08AtanValue.hi = N3.frac (863136912657) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39942974209 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-234934932735 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.lo) - (1 : Rat)) = N3.frac (-234934932735) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995117894794323985740857344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231279958814961056399 : Int) * (-234934932735 : Int) * (10995117894794323985740857344000 : Int) = (-10867148313429289219348721264253 : Int) * 200000029413683005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10867148313429289219348721264253) (10995117894794323985740857344000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10737419819135082017325056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (53946057041 : Int) * (10737419819135082017325056 : Int) = (14804880875596467359375 : Int) * 40000005882736601 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082P08AtanValue.lo) = N3.frac (14804880875596467359375) (10737419819135082017325056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995117894794323985740857344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10737419819135082017325056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995117894794323985740857344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10867148313429289219348721264253 : Int) * 10737419819135082017325056 + (14804880875596467359375 : Int) * 10995117894794323985740857344000) * (10995117894794323985740857344000 : Int) = (-10851988115412678436772721264253 : Int) * 10995117894794323985740857344000 * 10737419819135082017325056 := rfl
  have hBridge57 : ((q11EdgeS000G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P08AtanValue.lo)) = N3.frac (-10851988115412678436772721264253) (10995117894794323985740857344000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319543797095 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879479458457 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879479458457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (231279958814961056399 : Int) * (-1879479458457 : Int) * (439804715791772959429634293760000 : Int) = (-434685931745500269750337154516343 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.hi) - (1 : Rat))) = N3.frac (-434685931745500269750337154516343) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (863136912657 : Int) * (171798717106161312277200896 : Int) = (236878094009817916359375 : Int) * 40000005882736601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082P08AtanValue.hi) = N3.frac (236878094009817916359375) (171798717106161312277200896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-434685931745500269750337154516343 : Int) * 171798717106161312277200896 + (236878094009817916359375 : Int) * 439804715791772959429634293760000) * (439804715791772959429634293760000 : Int) = (-434079523824835135884457154516343 : Int) * 439804715791772959429634293760000 * 171798717106161312277200896 := rfl
  have hBridge77 : ((q11EdgeS000G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P08AtanValue.hi)) = N3.frac (-434079523824835135884457154516343) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995117894794323985740857344000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1085198651943 : Int) * 10995117894794323985740857344000 ≤ (-10851988115412678436772721264253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1955864569939290433926748700672 rfl
  have hInt80 : (-10851988115412678436772721264253 : Int) * 1099511627776 < ((-1085198651943 : Int)+1) * 10995117894794323985740857344000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9039253324855033551814108643327 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P08AtanValue.lo))) = N3.frac (-1085198651943) 1099511627776 := root129_rdn_cert (-1085198651943 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439804715791772959429634293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1085198649963 : Int)-1) * 439804715791772959429634293760000 < (-434079523824835135884457154516343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157273159882443622195147499896831 rfl
  have hInt84 : (-434079523824835135884457154516343 : Int) * 1099511627776 ≤ (-1085198649963 : Int) * 439804715791772959429634293760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282531555909329337234486793863168 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P08AtanValue.hi))) = N3.frac (-1085198649963) 1099511627776 := root129_rup_cert (-1085198649963 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082P08.g.lo = N3.frac (-1085198651943) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1085198651943 : Int) * 1099511627776 = (-1085198651943 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P08AtanValue.lo))) = q11EdgeS000G000082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082P08.g.hi = N3.frac (-1085198649963) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1085198649963 : Int) * 1099511627776 = (-1085198649963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P08AtanValue.hi))) = q11EdgeS000G000082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082P08.l.lo = N3.frac (39942974209) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39942974209 : Int) * 274877906944 = (39942974209 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.lo) = q11EdgeS000G000082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082P08.l.hi = N3.frac (319543797095) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319543797095 : Int) * 2199023255552 = (319543797095 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P08LogValue.hi) = q11EdgeS000G000082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082P08.a.lo = N3.frac (53946057041) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53946057041 : Int) * 34359738368 = (53946057041 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS000G000082P08AtanValue.lo = q11EdgeS000G000082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082P08.a.hi = N3.frac (863136912657) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (863136912657 : Int) * 549755813888 = (863136912657 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G000082P08AtanValue.hi = q11EdgeS000G000082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082P08_exact : edge (q11EdgeS000G000082X - pinnedEdge 8) q11EdgeS000G000082Y = q11EdgeS000G000082P08 := by
  rw [q11EdgeS000G000082P08U_exact]
  exact q11EdgeS000G000082P08AtU_exact

end Li2Lean.P0.Q11Data
end
