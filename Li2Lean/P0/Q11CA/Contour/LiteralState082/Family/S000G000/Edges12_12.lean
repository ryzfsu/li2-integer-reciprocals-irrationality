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
def q11EdgeS000G000082F03U : Rat := ((1181280098529955330149 : Rat) / 200000029413683005000)
def q11EdgeS000G000082F03LogArgument : Rat := ((1395422702032599982253018801157335588362201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082F03AtanArgument : Rat := ((1181280098529955330149 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082F03U_exact : q11EdgeS000G000082X + frequencyEdge 3 = q11EdgeS000G000082F03U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 2 + (7 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (1181280098529955330149 : Int) * 200000029413683005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G000082X + frequencyEdge 3) = N3.frac (1181280098529955330149) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082F03U = N3.frac (1181280098529955330149) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1181280098529955330149 : Int) * 200000029413683005000 = (1181280098529955330149 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X + frequencyEdge 3) = q11EdgeS000G000082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082F03LogArgument_exact : q11EdgeS000G000082F03U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082F03LogArgument := by
  have hBridge1 : q11EdgeS000G000082F03U = N3.frac (1181280098529955330149) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1181280098529955330149 : Int) * (1181280098529955330149 : Int) * (40000011765474067164747918625830025000000 : Int) = (1395422671182940972948918801157335588362201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082F03U * q11EdgeS000G000082F03U) = N3.frac (1395422671182940972948918801157335588362201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03U ^ 2) = (q11EdgeS000G000082F03U * q11EdgeS000G000082F03U) := pow_two q11EdgeS000G000082F03U
  have hBridge8 : (q11EdgeS000G000082F03U ^ 2) = N3.frac (1395422671182940972948918801157335588362201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1395422671182940972948918801157335588362201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (1395422702032599982253018801157335588362201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082F03U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (1395422702032599982253018801157335588362201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082F03LogArgument = N3.frac (1395422702032599982253018801157335588362201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1395422702032599982253018801157335588362201 : Int) * 40000011765474067164747918625830025000000 = (1395422702032599982253018801157335588362201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082F03U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082F03AtanArgument_exact : q11EdgeS000G000082F03U / q11EdgeS000G000082Y = q11EdgeS000G000082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G000082F03U = N3.frac (1181280098529955330149) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1181280098529955330149 : Int) * 40000005882736601 * (175640710000000000 : Int) = (1181280098529955330149 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082F03U / q11EdgeS000G000082Y) = N3.frac (1181280098529955330149) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082F03AtanArgument = N3.frac (1181280098529955330149) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1181280098529955330149 : Int) * 175640710000000000 = (1181280098529955330149 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082F03U / q11EdgeS000G000082Y) = q11EdgeS000G000082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082F03LogK : Int := 5
def q11EdgeS000G000082F03LogDown : Rat := ((1198658621295 : Rat) / 1099511627776)
def q11EdgeS000G000082F03LogUp : Rat := ((74916163831 : Rat) / 68719476736)
def q11EdgeS000G000082F03LogY : Rat := ((99146993519 : Rat) / 2298170249071)
theorem q11EdgeS000G000082F03LogK_exact : logRed q11EdgeS000G000082F03LogArgument = q11EdgeS000G000082F03LogK := by
  have hBridge1 : q11EdgeS000G000082F03LogArgument = N3.frac (1395422702032599982253018801157335588362201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2500151813100919937960931065203877477801 : Int) * 1395422702032599982253018801157335588362201 + (-87219189308846990771998851606501190140733 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082F03LogArgument.num = (1395422702032599982253018801157335588362201 : Int) ∧ q11EdgeS000G000082F03LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (2500151813100919937960931065203877477801) (-87219189308846990771998851606501190140733) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1395422702032599982253018801157335588362201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1395422702032599982253018801157335588362201 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1395422702032599982253018801157335588362201 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40000011765474067164747918625830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40000011765474067164747918625830025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40000011765474067164747918625830025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2560000752990340298543866792053121600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1395422702032599982253018801157335588362201 : Int) * 1 * (2560000752990340298543866792053121600000000 : Int) = (1395422702032599982253018801157335588362201 : Int) * 40000011765474067164747918625830025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082F03LogArgument / pow2z (6 : Int)) = N3.frac (1395422702032599982253018801157335588362201) (2560000752990340298543866792053121600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2560000752990340298543866792053121600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2560000752990340298543866792053121599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1395422702032599982253018801157335588362201 : Int) * 3 ≤ (4 : Int) * 2560000752990340298543866792053121600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6053734905863561247416410764740479634913397 rfl
  have hBridge42 : (q11EdgeS000G000082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2560000752990340298543866792053121600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2560000752990340298543866792053121599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1395422702032599982253018801157335588362201 : Int) * 3 < (2 : Int) * 2560000752990340298543866792053121600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933733399882880650328677180634236434913396 rfl
  have hBridge46 : (q11EdgeS000G000082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G000082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1395422702032599982253018801157335588362201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G000082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS000G000082F03LogDown_exact : rdn (q11EdgeS000G000082F03LogArgument / pow2z q11EdgeS000G000082F03LogK) = q11EdgeS000G000082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F03LogArgument = N3.frac (1395422702032599982253018801157335588362201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1280000376495170149271933396026560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1395422702032599982253018801157335588362201 : Int) * 1 * (1280000376495170149271933396026560800000000 : Int) = (1395422702032599982253018801157335588362201 : Int) * 40000011765474067164747918625830025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F03LogArgument / pow2z q11EdgeS000G000082F03LogK) = N3.frac (1395422702032599982253018801157335588362201) (1280000376495170149271933396026560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1280000376495170149271933396026560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198658621295 : Int) * 1280000376495170149271933396026560800000000 ≤ (1395422702032599982253018801157335588362201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666654951750381430169525714726067380094976 rfl
  have hInt18 : (1395422702032599982253018801157335588362201 : Int) * 1099511627776 < ((1198658621295 : Int)+1) * 1280000376495170149271933396026560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613345424744788719102407681300493419905023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082F03LogArgument / pow2z q11EdgeS000G000082F03LogK)) = N3.frac (1198658621295) 1099511627776 := root129_rdn_cert (1198658621295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F03LogDown = N3.frac (1198658621295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198658621295 : Int) * 1099511627776 = (1198658621295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082F03LogArgument / pow2z q11EdgeS000G000082F03LogK)) = q11EdgeS000G000082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F03LogUp_exact : rup (q11EdgeS000G000082F03LogArgument / pow2z q11EdgeS000G000082F03LogK) = q11EdgeS000G000082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F03LogArgument = N3.frac (1395422702032599982253018801157335588362201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1280000376495170149271933396026560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1395422702032599982253018801157335588362201 : Int) * 1 * (1280000376495170149271933396026560800000000 : Int) = (1395422702032599982253018801157335588362201 : Int) * 40000011765474067164747918625830025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F03LogArgument / pow2z q11EdgeS000G000082F03LogK) = N3.frac (1395422702032599982253018801157335588362201) (1280000376495170149271933396026560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1280000376495170149271933396026560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198658621296 : Int)-1) * 1280000376495170149271933396026560800000000 < (1395422702032599982253018801157335588362201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666654951750381430169525714726067380094975 rfl
  have hInt18 : (1395422702032599982253018801157335588362201 : Int) * 1099511627776 ≤ (1198658621296 : Int) * 1280000376495170149271933396026560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613345424744788719102407681300493419905024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082F03LogArgument / pow2z q11EdgeS000G000082F03LogK)) = N3.frac (1198658621296) 1099511627776 := root129_rup_cert (1198658621296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F03LogUp = N3.frac (74916163831) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198658621296 : Int) * 68719476736 = (74916163831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082F03LogArgument / pow2z q11EdgeS000G000082F03LogK)) = q11EdgeS000G000082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F03LogY_exact : logCoordinate q11EdgeS000G000082F03LogDown = q11EdgeS000G000082F03LogY := by
  have hBridge1 : q11EdgeS000G000082F03LogDown = N3.frac (1198658621295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198658621295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (99146993519 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082F03LogDown - (1 : Rat)) = N3.frac (99146993519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198658621295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2298170249071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082F03LogDown + (1 : Rat)) = N3.frac (2298170249071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99146993519 : Int) * 1099511627776 * (2298170249071 : Int) = (99146993519 : Int) * 1099511627776 * (2298170249071 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082F03LogDown - (1 : Rat)) / (q11EdgeS000G000082F03LogDown + (1 : Rat))) = N3.frac (99146993519) (2298170249071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082F03LogDown = ((q11EdgeS000G000082F03LogDown - (1 : Rat)) / (q11EdgeS000G000082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082F03LogDown = N3.frac (99146993519) (2298170249071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt23 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99146993519 : Int) * 2298170249071 = (99146993519 : Int) * 2298170249071 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082F03LogDown = q11EdgeS000G000082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082F03LogH0 : Rat := ((2035620593417029607075444708630915677446955350507715103352701228143230543669027266061081758539778200344797142824478252289306804 : Rat) / 2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495)
def q11EdgeS000G000082F03LogH1 : Rat := ((128536624685565515312932596428219723245093983480667362285738940257430883692664205987507826511187126469 : Rat) / 385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695)
def q11EdgeS000G000082F03LogH2 : Rat := ((14605156063320141244793966480320459133449934122641192749149802931269312872864 : Rat) / 72928685902957864974042494732052456264742181409673281559434043782202910570895)
def q11EdgeS000G000082F03LogH3 : Rat := ((2765624257952523037329632334426206791916241587590319 : Rat) / 19331343032181201608326571140900304002447317922002933)
def q11EdgeS000G000082F03LogH4 : Rat := ((58185922567780393592023700 : Rat) / 522877062877791155459941059)
def q11EdgeS000G000082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F03LogP1 : Rat := ((9830126323856628003361 : Rat) / 5281586493715062176363041)
def q11EdgeS000G000082F03LogP2 : Rat := ((96631383542979023299449608679348253427296321 : Rat) / 27895155890593364514179756336075474751006230767681)
def q11EdgeS000G000082F03LogP3 : Rat := ((949898707076524247919183024549823949192963402191365155634730934881 : Rat) / 147330678591834070654631302488994861140893295777117740524109179357985677921)
def q11EdgeS000G000082F03LogP4 : Rat := ((9337624285430317217656297394212691541188004881718202646239895081302363551936571940135041 : Rat) / 778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761)
def q11EdgeS000G000082F03LogP5 : Rat := ((91790026290491497111286646382424261872464090551124259816800434515366657011725641908130212354777061192541872801 : Rat) / 4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201)
def q11EdgeS000G000082F03LogP6 : Rat := ((902307553705652417311014751552050640294672274489475276783001389748018282949772521243970595573161454027661243200478302804908262484161 : Rat) / 21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241)
theorem q11EdgeS000G000082F03LogH6_exact : hsum (q11EdgeS000G000082F03LogY ^ 2) 6 0 = q11EdgeS000G000082F03LogH6 := by
  have hBridge1 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt2 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge6 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge8 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082F03LogH5_exact : hsum (q11EdgeS000G000082F03LogY ^ 2) 5 1 = q11EdgeS000G000082F03LogH5 := by
  have hBridge1 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt2 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge6 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge8 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9830126323856628003361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5281586493715062176363041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH6)) = q11EdgeS000G000082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 5 0 q11EdgeS000G000082F03LogH6 q11EdgeS000G000082F03LogH5 q11EdgeS000G000082F03LogH6_exact hBridge32
theorem q11EdgeS000G000082F03LogH4_exact : hsum (q11EdgeS000G000082F03LogY ^ 2) 4 2 = q11EdgeS000G000082F03LogH4 := by
  have hBridge1 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt2 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge6 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge8 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F03LogH4 = N3.frac (58185922567780393592023700) (522877062877791155459941059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58097451430865683939993451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9830126323856628003361 : Int) * (1 : Int) * (58097451430865683939993451 : Int) = (9830126323856628003361 : Int) * 5281586493715062176363041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH5) = N3.frac (9830126323856628003361) (58097451430865683939993451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58097451430865683939993451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522877062877791155459941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58097451430865683939993451 + (9830126323856628003361 : Int) * 9) * (522877062877791155459941059 : Int) = (58185922567780393592023700 : Int) * 9 * 58097451430865683939993451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH5)) = N3.frac (58185922567780393592023700) (522877062877791155459941059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522877062877791155459941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522877062877791155459941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58185922567780393592023700 : Int) * 522877062877791155459941059 = (58185922567780393592023700 : Int) * 522877062877791155459941059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH5)) = q11EdgeS000G000082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 4 1 q11EdgeS000G000082F03LogH5 q11EdgeS000G000082F03LogH4 q11EdgeS000G000082F03LogH5_exact hBridge32
theorem q11EdgeS000G000082F03LogH3_exact : hsum (q11EdgeS000G000082F03LogY ^ 2) 3 3 = q11EdgeS000G000082F03LogH3 := by
  have hBridge1 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt2 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge6 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge8 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F03LogH3 = N3.frac (2765624257952523037329632334426206791916241587590319) (19331343032181201608326571140900304002447317922002933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F03LogH4 = N3.frac (58185922567780393592023700) (522877062877791155459941059) := rfl
  have hInt19 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522877062877791155459941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2761620433168743086903795877271472000349616846000419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9830126323856628003361 : Int) * (58185922567780393592023700 : Int) * (2761620433168743086903795877271472000349616846000419 : Int) = (571974969111421489405208164962113080946391655700 : Int) * 5281586493715062176363041 * 522877062877791155459941059 := rfl
  have hBridge23 : ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH4) = N3.frac (571974969111421489405208164962113080946391655700) (2761620433168743086903795877271472000349616846000419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2761620433168743086903795877271472000349616846000419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19331343032181201608326571140900304002447317922002933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2761620433168743086903795877271472000349616846000419 + (571974969111421489405208164962113080946391655700 : Int) * 7) * (19331343032181201608326571140900304002447317922002933 : Int) = (2765624257952523037329632334426206791916241587590319 : Int) * 7 * 2761620433168743086903795877271472000349616846000419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH4)) = N3.frac (2765624257952523037329632334426206791916241587590319) (19331343032181201608326571140900304002447317922002933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19331343032181201608326571140900304002447317922002933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19331343032181201608326571140900304002447317922002933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2765624257952523037329632334426206791916241587590319 : Int) * 19331343032181201608326571140900304002447317922002933 = (2765624257952523037329632334426206791916241587590319 : Int) * 19331343032181201608326571140900304002447317922002933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH4)) = q11EdgeS000G000082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 3 2 q11EdgeS000G000082F03LogH4 q11EdgeS000G000082F03LogH3 q11EdgeS000G000082F03LogH4_exact hBridge32
theorem q11EdgeS000G000082F03LogH2_exact : hsum (q11EdgeS000G000082F03LogY ^ 2) 2 4 = q11EdgeS000G000082F03LogH2 := by
  have hBridge1 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt2 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge6 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge8 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F03LogH2 = N3.frac (14605156063320141244793966480320459133449934122641192749149802931269312872864) (72928685902957864974042494732052456264742181409673281559434043782202910570895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F03LogH3 = N3.frac (2765624257952523037329632334426206791916241587590319) (19331343032181201608326571140900304002447317922002933) := rfl
  have hInt19 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19331343032181201608326571140900304002447317922002933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14585737180591572994808498946410491252948436281934656311886808756440582114179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9830126323856628003361 : Int) * (2765624257952523037329632334426206791916241587590319 : Int) * (14585737180591572994808498946410491252948436281934656311886808756440582114179 : Int) = (3883776545713649997093506781993576100299568141307287452598834965746151737 : Int) * 5281586493715062176363041 * 19331343032181201608326571140900304002447317922002933 := rfl
  have hBridge23 : ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH3) = N3.frac (3883776545713649997093506781993576100299568141307287452598834965746151737) (14585737180591572994808498946410491252948436281934656311886808756440582114179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14585737180591572994808498946410491252948436281934656311886808756440582114179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72928685902957864974042494732052456264742181409673281559434043782202910570895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14585737180591572994808498946410491252948436281934656311886808756440582114179 + (3883776545713649997093506781993576100299568141307287452598834965746151737 : Int) * 5) * (72928685902957864974042494732052456264742181409673281559434043782202910570895 : Int) = (14605156063320141244793966480320459133449934122641192749149802931269312872864 : Int) * 5 * 14585737180591572994808498946410491252948436281934656311886808756440582114179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH3)) = N3.frac (14605156063320141244793966480320459133449934122641192749149802931269312872864) (72928685902957864974042494732052456264742181409673281559434043782202910570895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72928685902957864974042494732052456264742181409673281559434043782202910570895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72928685902957864974042494732052456264742181409673281559434043782202910570895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14605156063320141244793966480320459133449934122641192749149802931269312872864 : Int) * 72928685902957864974042494732052456264742181409673281559434043782202910570895 = (14605156063320141244793966480320459133449934122641192749149802931269312872864 : Int) * 72928685902957864974042494732052456264742181409673281559434043782202910570895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH3)) = q11EdgeS000G000082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 2 3 q11EdgeS000G000082F03LogH3 q11EdgeS000G000082F03LogH2 q11EdgeS000G000082F03LogH3_exact hBridge32
theorem q11EdgeS000G000082F03LogH1_exact : hsum (q11EdgeS000G000082F03LogY ^ 2) 1 5 = q11EdgeS000G000082F03LogH1 := by
  have hBridge1 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt2 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge6 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge8 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F03LogH1 = N3.frac (128536624685565515312932596428219723245093983480667362285738940257430883692664205987507826511187126469) (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F03LogH2 = N3.frac (14605156063320141244793966480320459133449934122641192749149802931269312872864) (72928685902957864974042494732052456264742181409673281559434043782202910570895) := rfl
  have hInt19 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72928685902957864974042494732052456264742181409673281559434043782202910570895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9830126323856628003361 : Int) * (14605156063320141244793966480320459133449934122641192749149802931269312872864 : Int) * (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 : Int) = (143570529082077560903824892092842167445028442828517112442669321913448778488963015398723903157695904 : Int) * 5281586493715062176363041 * 72928685902957864974042494732052456264742181409673281559434043782202910570895 := rfl
  have hBridge23 : ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH2) = N3.frac (143570529082077560903824892092842167445028442828517112442669321913448778488963015398723903157695904) (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 + (143570529082077560903824892092842167445028442828517112442669321913448778488963015398723903157695904 : Int) * 3) * (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 : Int) = (128536624685565515312932596428219723245093983480667362285738940257430883692664205987507826511187126469 : Int) * 3 * 385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH2)) = N3.frac (128536624685565515312932596428219723245093983480667362285738940257430883692664205987507826511187126469) (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128536624685565515312932596428219723245093983480667362285738940257430883692664205987507826511187126469 : Int) * 385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 = (128536624685565515312932596428219723245093983480667362285738940257430883692664205987507826511187126469 : Int) * 385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH2)) = q11EdgeS000G000082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 1 4 q11EdgeS000G000082F03LogH2 q11EdgeS000G000082F03LogH1 q11EdgeS000G000082F03LogH2_exact hBridge32
theorem q11EdgeS000G000082F03LogH0_exact : hsum (q11EdgeS000G000082F03LogY ^ 2) 0 6 = q11EdgeS000G000082F03LogH0 := by
  have hBridge1 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt2 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge6 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge8 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F03LogH0 = N3.frac (2035620593417029607075444708630915677446955350507715103352701228143230543669027266061081758539778200344797142824478252289306804) (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F03LogH1 = N3.frac (128536624685565515312932596428219723245093983480667362285738940257430883692664205987507826511187126469) (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695) := rfl
  have hInt19 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9830126323856628003361 : Int) * (128536624685565515312932596428219723245093983480667362285738940257430883692664205987507826511187126469 : Int) * (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 : Int) = (1263531257901257242381876510293451002679252809301480258319857803829326707697620934518799648093849076614285954163986464062309 : Int) * 5281586493715062176363041 * 385179162469450313256086314608380643232946865113516535519888812806552304742525728916327307824088291695 := rfl
  have hBridge23 : ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH1) = N3.frac (1263531257901257242381876510293451002679252809301480258319857803829326707697620934518799648093849076614285954163986464062309) (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 + (1263531257901257242381876510293451002679252809301480258319857803829326707697620934518799648093849076614285954163986464062309 : Int) * 1) * (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 : Int) = (2035620593417029607075444708630915677446955350507715103352701228143230543669027266061081758539778200344797142824478252289306804 : Int) * 1 * 2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH1)) = N3.frac (2035620593417029607075444708630915677446955350507715103352701228143230543669027266061081758539778200344797142824478252289306804) (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2035620593417029607075444708630915677446955350507715103352701228143230543669027266061081758539778200344797142824478252289306804 : Int) * 2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 = (2035620593417029607075444708630915677446955350507715103352701228143230543669027266061081758539778200344797142824478252289306804 : Int) * 2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F03LogY ^ 2) * q11EdgeS000G000082F03LogH1)) = q11EdgeS000G000082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 0 5 q11EdgeS000G000082F03LogH1 q11EdgeS000G000082F03LogH0 q11EdgeS000G000082F03LogH1_exact hBridge32
theorem q11EdgeS000G000082F03LogP0_exact : (q11EdgeS000G000082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F03LogP0 := by
  have hBridge1 : q11EdgeS000G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082F03LogP1_exact : (q11EdgeS000G000082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F03LogP1 := by
  have hBridge1 : q11EdgeS000G000082F03LogP1 = N3.frac (9830126323856628003361) (5281586493715062176363041) := rfl
  have hBridge2 : q11EdgeS000G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt4 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge8 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge10 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9830126323856628003361 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 1 * 5281586493715062176363041 := rfl
  have hBridge15 : (q11EdgeS000G000082F03LogP0 * (q11EdgeS000G000082F03LogY ^ 2)) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9830126323856628003361 : Int) * 5281586493715062176363041 = (9830126323856628003361 : Int) * 5281586493715062176363041 := rfl
  have hBridge19 : (q11EdgeS000G000082F03LogP0 * (q11EdgeS000G000082F03LogY ^ 2)) = q11EdgeS000G000082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 0 q11EdgeS000G000082F03LogP0 q11EdgeS000G000082F03LogP1 q11EdgeS000G000082F03LogP0_exact hBridge19
theorem q11EdgeS000G000082F03LogP2_exact : (q11EdgeS000G000082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F03LogP2 := by
  have hBridge1 : q11EdgeS000G000082F03LogP2 = N3.frac (96631383542979023299449608679348253427296321) (27895155890593364514179756336075474751006230767681) := rfl
  have hBridge2 : q11EdgeS000G000082F03LogP1 = N3.frac (9830126323856628003361) (5281586493715062176363041) := rfl
  have hBridge3 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt4 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge8 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge10 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge9.trans hBridge8
  have hInt11 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27895155890593364514179756336075474751006230767681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9830126323856628003361 : Int) * (9830126323856628003361 : Int) * (27895155890593364514179756336075474751006230767681 : Int) = (96631383542979023299449608679348253427296321 : Int) * 5281586493715062176363041 * 5281586493715062176363041 := rfl
  have hBridge15 : (q11EdgeS000G000082F03LogP1 * (q11EdgeS000G000082F03LogY ^ 2)) = N3.frac (96631383542979023299449608679348253427296321) (27895155890593364514179756336075474751006230767681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27895155890593364514179756336075474751006230767681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27895155890593364514179756336075474751006230767681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96631383542979023299449608679348253427296321 : Int) * 27895155890593364514179756336075474751006230767681 = (96631383542979023299449608679348253427296321 : Int) * 27895155890593364514179756336075474751006230767681 := rfl
  have hBridge19 : (q11EdgeS000G000082F03LogP1 * (q11EdgeS000G000082F03LogY ^ 2)) = q11EdgeS000G000082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 1 q11EdgeS000G000082F03LogP1 q11EdgeS000G000082F03LogP2 q11EdgeS000G000082F03LogP1_exact hBridge19
theorem q11EdgeS000G000082F03LogP3_exact : (q11EdgeS000G000082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F03LogP3 := by
  have hBridge1 : q11EdgeS000G000082F03LogP3 = N3.frac (949898707076524247919183024549823949192963402191365155634730934881) (147330678591834070654631302488994861140893295777117740524109179357985677921) := rfl
  have hBridge2 : q11EdgeS000G000082F03LogP2 = N3.frac (96631383542979023299449608679348253427296321) (27895155890593364514179756336075474751006230767681) := rfl
  have hBridge3 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt4 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge8 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge10 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge9.trans hBridge8
  have hInt11 : (27895155890593364514179756336075474751006230767681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147330678591834070654631302488994861140893295777117740524109179357985677921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96631383542979023299449608679348253427296321 : Int) * (9830126323856628003361 : Int) * (147330678591834070654631302488994861140893295777117740524109179357985677921 : Int) = (949898707076524247919183024549823949192963402191365155634730934881 : Int) * 27895155890593364514179756336075474751006230767681 * 5281586493715062176363041 := rfl
  have hBridge15 : (q11EdgeS000G000082F03LogP2 * (q11EdgeS000G000082F03LogY ^ 2)) = N3.frac (949898707076524247919183024549823949192963402191365155634730934881) (147330678591834070654631302488994861140893295777117740524109179357985677921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147330678591834070654631302488994861140893295777117740524109179357985677921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147330678591834070654631302488994861140893295777117740524109179357985677921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (949898707076524247919183024549823949192963402191365155634730934881 : Int) * 147330678591834070654631302488994861140893295777117740524109179357985677921 = (949898707076524247919183024549823949192963402191365155634730934881 : Int) * 147330678591834070654631302488994861140893295777117740524109179357985677921 := rfl
  have hBridge19 : (q11EdgeS000G000082F03LogP2 * (q11EdgeS000G000082F03LogY ^ 2)) = q11EdgeS000G000082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 2 q11EdgeS000G000082F03LogP2 q11EdgeS000G000082F03LogP3 q11EdgeS000G000082F03LogP2_exact hBridge19
theorem q11EdgeS000G000082F03LogP4_exact : (q11EdgeS000G000082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F03LogP4 := by
  have hBridge1 : q11EdgeS000G000082F03LogP4 = N3.frac (9337624285430317217656297394212691541188004881718202646239895081302363551936571940135041) (778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761) := rfl
  have hBridge2 : q11EdgeS000G000082F03LogP3 = N3.frac (949898707076524247919183024549823949192963402191365155634730934881) (147330678591834070654631302488994861140893295777117740524109179357985677921) := rfl
  have hBridge3 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt4 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge8 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge10 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge9.trans hBridge8
  have hInt11 : (147330678591834070654631302488994861140893295777117740524109179357985677921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (949898707076524247919183024549823949192963402191365155634730934881 : Int) * (9830126323856628003361 : Int) * (778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761 : Int) = (9337624285430317217656297394212691541188004881718202646239895081302363551936571940135041 : Int) * 147330678591834070654631302488994861140893295777117740524109179357985677921 * 5281586493715062176363041 := rfl
  have hBridge15 : (q11EdgeS000G000082F03LogP3 * (q11EdgeS000G000082F03LogY ^ 2)) = N3.frac (9337624285430317217656297394212691541188004881718202646239895081302363551936571940135041) (778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9337624285430317217656297394212691541188004881718202646239895081302363551936571940135041 : Int) * 778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761 = (9337624285430317217656297394212691541188004881718202646239895081302363551936571940135041 : Int) * 778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761 := rfl
  have hBridge19 : (q11EdgeS000G000082F03LogP3 * (q11EdgeS000G000082F03LogY ^ 2)) = q11EdgeS000G000082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 3 q11EdgeS000G000082F03LogP3 q11EdgeS000G000082F03LogP4 q11EdgeS000G000082F03LogP3_exact hBridge19
theorem q11EdgeS000G000082F03LogP5_exact : (q11EdgeS000G000082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F03LogP5 := by
  have hBridge1 : q11EdgeS000G000082F03LogP5 = N3.frac (91790026290491497111286646382424261872464090551124259816800434515366657011725641908130212354777061192541872801) (4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201) := rfl
  have hBridge2 : q11EdgeS000G000082F03LogP4 = N3.frac (9337624285430317217656297394212691541188004881718202646239895081302363551936571940135041) (778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761) := rfl
  have hBridge3 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt4 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge8 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge10 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge9.trans hBridge8
  have hInt11 : (778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9337624285430317217656297394212691541188004881718202646239895081302363551936571940135041 : Int) * (9830126323856628003361 : Int) * (4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201 : Int) = (91790026290491497111286646382424261872464090551124259816800434515366657011725641908130212354777061192541872801 : Int) * 778139722160505683345628918400768976228175485077811182868462248094045060085910563467327894594117761 * 5281586493715062176363041 := rfl
  have hBridge15 : (q11EdgeS000G000082F03LogP4 * (q11EdgeS000G000082F03LogY ^ 2)) = N3.frac (91790026290491497111286646382424261872464090551124259816800434515366657011725641908130212354777061192541872801) (4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91790026290491497111286646382424261872464090551124259816800434515366657011725641908130212354777061192541872801 : Int) * 4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201 = (91790026290491497111286646382424261872464090551124259816800434515366657011725641908130212354777061192541872801 : Int) * 4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201 := rfl
  have hBridge19 : (q11EdgeS000G000082F03LogP4 * (q11EdgeS000G000082F03LogY ^ 2)) = q11EdgeS000G000082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 4 q11EdgeS000G000082F03LogP4 q11EdgeS000G000082F03LogP5 q11EdgeS000G000082F03LogP4_exact hBridge19
theorem q11EdgeS000G000082F03LogP6_exact : (q11EdgeS000G000082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F03LogP6 := by
  have hBridge1 : q11EdgeS000G000082F03LogP6 = N3.frac (902307553705652417311014751552050640294672274489475276783001389748018282949772521243970595573161454027661243200478302804908262484161) (21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241) := rfl
  have hBridge2 : q11EdgeS000G000082F03LogP5 = N3.frac (91790026290491497111286646382424261872464090551124259816800434515366657011725641908130212354777061192541872801) (4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201) := rfl
  have hBridge3 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hInt4 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge8 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge10 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge9.trans hBridge8
  have hInt11 : (4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91790026290491497111286646382424261872464090551124259816800434515366657011725641908130212354777061192541872801 : Int) * (9830126323856628003361 : Int) * (21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241 : Int) = (902307553705652417311014751552050640294672274489475276783001389748018282949772521243970595573161454027661243200478302804908262484161 : Int) * 4109812246786117878450631984082065103927830500400835602210871455231113569618847767932450422003402729834712842162251042071201 * 5281586493715062176363041 := rfl
  have hBridge15 : (q11EdgeS000G000082F03LogP5 * (q11EdgeS000G000082F03LogY ^ 2)) = N3.frac (902307553705652417311014751552050640294672274489475276783001389748018282949772521243970595573161454027661243200478302804908262484161) (21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (902307553705652417311014751552050640294672274489475276783001389748018282949772521243970595573161454027661243200478302804908262484161 : Int) * 21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241 = (902307553705652417311014751552050640294672274489475276783001389748018282949772521243970595573161454027661243200478302804908262484161 : Int) * 21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241 := rfl
  have hBridge19 : (q11EdgeS000G000082F03LogP5 * (q11EdgeS000G000082F03LogY ^ 2)) = q11EdgeS000G000082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03LogY ^ 2) 5 q11EdgeS000G000082F03LogP5 q11EdgeS000G000082F03LogP6 q11EdgeS000G000082F03LogP5_exact hBridge19
def q11EdgeS000G000082F03LogPositive : QI := ⟨((1952772734899 : Rat) / 549755813888), ((488193183725 : Rat) / 137438953472)⟩
theorem q11EdgeS000G000082F03LogPositive_exact : logPos q11EdgeS000G000082F03LogArgument q11EdgeS000G000082F03LogK = q11EdgeS000G000082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082F03LogArgument q11EdgeS000G000082F03LogK q11EdgeS000G000082F03LogDown q11EdgeS000G000082F03LogUp q11EdgeS000G000082F03LogY q11EdgeS000G000082F03LogH0 q11EdgeS000G000082F03LogP6 q11EdgeS000G000082F03LogPositive
    q11EdgeS000G000082F03LogDown_exact q11EdgeS000G000082F03LogUp_exact q11EdgeS000G000082F03LogY_exact q11EdgeS000G000082F03LogH0_exact q11EdgeS000G000082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F03LogDown = N3.frac (1198658621295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082F03LogUp = N3.frac (74916163831) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G000082F03LogY = N3.frac (99146993519) (2298170249071) := rfl
  have hBridge7 : q11EdgeS000G000082F03LogH0 = N3.frac (2035620593417029607075444708630915677446955350507715103352701228143230543669027266061081758539778200344797142824478252289306804) (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495) := rfl
  have hBridge8 : q11EdgeS000G000082F03LogP6 = N3.frac (902307553705652417311014751552050640294672274489475276783001389748018282949772521243970595573161454027661243200478302804908262484161) (21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198658621295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198658621294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2298170249071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2298170249070 rfl
  have hInt15 : (0 : Int) * 2298170249071 ≤ (99146993519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99146993519 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G000082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99146993519 : Int) * (2035620593417029607075444708630915677446955350507715103352701228143230543669027266061081758539778200344797142824478252289306804 : Int) * (4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 : Int) = (201825661782661168516940233070672240034868776603070802711608683837860219116875892829192361772072512133283085884988262634284348609190603276 : Int) * 2298170249071 * 2034357062159128349833062832120622226444276097698413623094381370339401216961329645126562958891684351268182856870314265825244495 := rfl
  have hBridge21 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0) = N3.frac (201825661782661168516940233070672240034868776603070802711608683837860219116875892829192361772072512133283085884988262634284348609190603276) (4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (201825661782661168516940233070672240034868776603070802711608683837860219116875892829192361772072512133283085884988262634284348609190603276 : Int) * (4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 : Int) = (403651323565322337033880466141344480069737553206141605423217367675720438233751785658384723544145024266566171769976525268568697218381206552 : Int) * 1 * 4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) = N3.frac (403651323565322337033880466141344480069737553206141605423217367675720438233751785658384723544145024266566171769976525268568697218381206552) (4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49884839189573332115666510820413479323862379104138445980756597630411404713769588419538702621948340785412716906700812865784964553496189068548752682622186876648111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99146993519 : Int) * (902307553705652417311014751552050640294672274489475276783001389748018282949772521243970595573161454027661243200478302804908262484161 : Int) * (49884839189573332115666510820413479323862379104138445980756597630411404713769588419538702621948340785412716906700812865784964553496189068548752682622186876648111 : Int) = (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559 : Int) * 2298170249071 * 21706328854330314136361034459084517492275385539631922024521313506339099534144005165308568162223838990222183638752273233972037706021219314557946882241 := rfl
  have hBridge31 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) = N3.frac (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559) (49884839189573332115666510820413479323862379104138445980756597630411404713769588419538702621948340785412716906700812865784964553496189068548752682622186876648111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2298170249071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (99146993519 : Int) * (99146993519 : Int) * (5281586493715062176363041 : Int) = (9830126323856628003361 : Int) * 2298170249071 * 2298170249071 := rfl
  have hBridge36 : (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) = N3.frac (9830126323856628003361) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G000082F03LogY ^ 2) = (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogY) := pow_two q11EdgeS000G000082F03LogY
  have hBridge38 : (q11EdgeS000G000082F03LogY ^ 2) = N3.frac (9830126323856628003361) (5281586493715062176363041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5281586493715062176363041 - (9830126323856628003361 : Int) * 1) * (5281586493715062176363041 : Int) = (5271756367391205548359680 : Int) * 1 * 5281586493715062176363041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2)) = N3.frac (5271756367391205548359680) (5281586493715062176363041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49884839189573332115666510820413479323862379104138445980756597630411404713769588419538702621948340785412716906700812865784964553496189068548752682622186876648111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5281586493715062176363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49791993172290019422565692311525452406501285724892969711973221266553383061374804994606001509634141445000900334543825535930080244267657093639882524184089492193280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5271756367391205548359680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559 : Int) * 5281586493715062176363041 * (49791993172290019422565692311525452406501285724892969711973221266553383061374804994606001509634141445000900334543825535930080244267657093639882524184089492193280 : Int) = (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559 : Int) * 49884839189573332115666510820413479323862379104138445980756597630411404713769588419538702621948340785412716906700812865784964553496189068548752682622186876648111 * (5271756367391205548359680 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))) = N3.frac (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559) (49791993172290019422565692311525452406501285724892969711973221266553383061374804994606001509634141445000900334543825535930080244267657093639882524184089492193280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49791993172290019422565692311525452406501285724892969711973221266553383061374804994606001509634141445000900334543825535930080244267657093639882524184089492193280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24895996586145009711282846155762726203250642862446484855986610633276691530687402497303000754817070722500450167271912767965040122133828546819941262092044746096640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559 : Int) * (24895996586145009711282846155762726203250642862446484855986610633276691530687402497303000754817070722500450167271912767965040122133828546819941262092044746096640 : Int) = (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559 : Int) * 1 * 49791993172290019422565692311525452406501285724892969711973221266553383061374804994606001509634141445000900334543825535930080244267657093639882524184089492193280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2)))) = N3.frac (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559) (24895996586145009711282846155762726203250642862446484855986610633276691530687402497303000754817070722500450167271912767965040122133828546819941262092044746096640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G000082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G000082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G000082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G000082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((74916163831 : Int) * 1099511627776 - (1198658621295 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G000082F03LogUp - q11EdgeS000G000082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198658621295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198658621295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198658621295 : Int) = (1 : Int) * 1099511627776 * (1198658621295 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G000082F03LogUp - q11EdgeS000G000082F03LogDown) / q11EdgeS000G000082F03LogDown) = N3.frac (1) (1198658621295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24895996586145009711282846155762726203250642862446484855986610633276691530687402497303000754817070722500450167271912767965040122133828546819941262092044746096640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((403651323565322337033880466141344480069737553206141605423217367675720438233751785658384723544145024266566171769976525268568697218381206552 : Int) * 24895996586145009711282846155762726203250642862446484855986610633276691530687402497303000754817070722500450167271912767965040122133828546819941262092044746096640 - (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559 : Int) * 4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145) * (54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608 : Int) = (4728780967136390487734869824907648264403923198505643084426674106611576418996247720787184388045123985435385027736893602368696583673101513808520821097752912861311 : Int) * 4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 * 24895996586145009711282846155762726203250642862446484855986610633276691530687402497303000754817070722500450167271912767965040122133828546819941262092044746096640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))))) = N3.frac (4728780967136390487734869824907648264403923198505643084426674106611576418996247720787184388045123985435385027736893602368696583673101513808520821097752912861311) (54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G000082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4728780967136390487734869824907648264403923198505643084426674106611576418996247720787184388045123985435385027736893602368696583673101513808520821097752912861311 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608) * (5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 : Int) = (18553854867669792002971206046172937511813618486535799416413222028937011660569389549407584487609625603338198837284798045643114480333709643826977793291189774153316843718282238543 : Int) * 54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))))) + ((q11EdgeS000G000082F03LogK : Rat) * L2.lo)) = N3.frac (18553854867669792002971206046172937511813618486535799416413222028937011660569389549407584487609625603338198837284798045643114480333709643826977793291189774153316843718282238543) (5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24895996586145009711282846155762726203250642862446484855986610633276691530687402497303000754817070722500450167271912767965040122133828546819941262092044746096640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30428440271955011869345700857043332026195230165212370379539190774004845204173491941148112033665308660833883537776782271957271260385790446113261542556943578562560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((403651323565322337033880466141344480069737553206141605423217367675720438233751785658384723544145024266566171769976525268568697218381206552 : Int) * 24895996586145009711282846155762726203250642862446484855986610633276691530687402497303000754817070722500450167271912767965040122133828546819941262092044746096640 + (89461081179399064652801862979444560024455672249036994300914969958714761742714604366300242457118808772821145726325305105898359021906661507152559 : Int) * 4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145) * (30428440271955011869345700857043332026195230165212370379539190774004845204173491941148112033665308660833883537776782271957271260385790446113261542556943578562560 : Int) = (2627100537297994934090903896813073742628955726700948440017573334652417412790064188406742253327435109531362132810917890434298766391357766534055843048368635740317 : Int) * 4675298876241591828772107230165443041262940562149855166028393951613563986589019460315849236554264959664712850891222479837646644433621614145 * 24895996586145009711282846155762726203250642862446484855986610633276691530687402497303000754817070722500450167271912767965040122133828546819941262092044746096640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))))) = N3.frac (2627100537297994934090903896813073742628955726700948440017573334652417412790064188406742253327435109531362132810917890434298766391357766534055843048368635740317) (30428440271955011869345700857043332026195230165212370379539190774004845204173491941148112033665308660833883537776782271957271260385790446113261542556943578562560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (30428440271955011869345700857043332026195230165212370379539190774004845204173491941148112033665308660833883537776782271957271260385790446113261542556943578562560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198658621295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2627100537297994934090903896813073742628955726700948440017573334652417412790064188406742253327435109531362132810917890434298766391357766534055843048368635740317 : Int) * 1198658621295 + (1 : Int) * 30428440271955011869345700857043332026195230165212370379539190774004845204173491941148112033665308660833883537776782271957271260385790446113261542556943578562560) * (54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608 : Int) = (4728780967182084618943677647194080294883096530000224771696642880131173762317881074426493608173735378749123721256595735313924744847704906003312211625298437990273 : Int) * 30428440271955011869345700857043332026195230165212370379539190774004845204173491941148112033665308660833883537776782271957271260385790446113261542556943578562560 * 1198658621295 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))))) + ((q11EdgeS000G000082F03LogUp - q11EdgeS000G000082F03LogDown) / q11EdgeS000G000082F03LogDown)) = N3.frac (4728780967182084618943677647194080294883096530000224771696642880131173762317881074426493608173735378749123721256595735313924744847704906003312211625298437990273) (54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G000082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4728780967182084618943677647194080294883096530000224771696642880131173762317881074426493608173735378749123721256595735313924744847704906003312211625298437990273 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608) * (5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 : Int) = (18553854867674149734931756715340840185277753145273742271819575583186442190806347678394453615547531183933603624522221933934734078056201330899961232915119526421534059626620069297 : Int) * 54771192489519021364822261542677997647151414297382266683170543393208721367512285494066601660597555589500990367998208089523088268694422803003870776602498441412608 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))))) + ((q11EdgeS000G000082F03LogUp - q11EdgeS000G000082F03LogDown) / q11EdgeS000G000082F03LogDown)) + ((q11EdgeS000G000082F03LogK : Rat) * L2.hi)) = N3.frac (18553854867674149734931756715340840185277753145273742271819575583186442190806347678394453615547531183933603624522221933934734078056201330899961232915119526421534059626620069297) (5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905545469798 : Int) * 5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 ≤ (18553854867669792002971206046172937511813618486535799416413222028937011660569389549407584487609625603338198837284798045643114480333709643826977793291189774153316843718282238543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3245107925255705120982274649569889458771119798334605219354139376681432640116186410878595568835986799639374761824185626177545401198455479115845944821638987767104471003056570368 rfl
  have hInt114 : (18553854867669792002971206046172937511813618486535799416413222028937011660569389549407584487609625603338198837284798045643114480333709643826977793291189774153316843718282238543 : Int) * 1099511627776 < ((3905545469798 : Int)+1) * 5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1978280030364013560813061267204669337839847293929786363437240875509035324772604243691659869071952690631334311051620046422541599523897769766816902373270913032895528996943429631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))))) + ((q11EdgeS000G000082F03LogK : Rat) * L2.lo))) = N3.frac (3905545469798) 1099511627776 := root129_rdn_cert (3905545469798 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905545469800 : Int)-1) * 5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 < (18553854867674149734931756715340840185277753145273742271819575583186442190806347678394453615547531183933603624522221933934734078056201330899961232915119526421534059626620069297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2813096930992552513313662685288230046373963467579412001917243346359584072335240345196503303575924190411555289374231624816595580720540843831602295930668299890475173854389993471 rfl
  have hInt118 : (18553854867674149734931756715340840185277753145273742271819575583186442190806347678394453615547531183933603624522221933934734078056201330899961232915119526421534059626620069297 : Int) * 1099511627776 ≤ (3905545469800 : Int) * 5223387955619718681795335916774558796610967092264391582791380252190467964888790654570255437907939490270709072875805672600087000722353248882662847194909900800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2410291024627166168481673231486328750237003624684979580874136905830883892553550309373752134332015299859153783501574047783491420001812405051060551264241600909524826145610006528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))))) + ((q11EdgeS000G000082F03LogUp - q11EdgeS000G000082F03LogDown) / q11EdgeS000G000082F03LogDown)) + ((q11EdgeS000G000082F03LogK : Rat) * L2.hi))) = N3.frac (3905545469800) 1099511627776 := root129_rup_cert (3905545469800 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G000082F03LogPositive.lo = N3.frac (1952772734899) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G000082F03LogPositive.hi = N3.frac (488193183725) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905545469798 : Int) * 549755813888 = (1952772734899 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))))) + ((q11EdgeS000G000082F03LogK : Rat) * L2.lo))) = q11EdgeS000G000082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905545469800 : Int) * 137438953472 = (488193183725 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F03LogY * q11EdgeS000G000082F03LogP6) / ((1 : Rat) - (q11EdgeS000G000082F03LogY ^ 2))))) + ((q11EdgeS000G000082F03LogUp - q11EdgeS000G000082F03LogDown) / q11EdgeS000G000082F03LogDown)) + ((q11EdgeS000G000082F03LogK : Rat) * L2.hi))) = q11EdgeS000G000082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G000082F03LogValue : QI := ⟨((1952772734899 : Rat) / 549755813888), ((488193183725 : Rat) / 137438953472)⟩
theorem q11EdgeS000G000082F03LogValue_exact : logI q11EdgeS000G000082F03LogArgument = q11EdgeS000G000082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082F03LogArgument q11EdgeS000G000082F03LogK q11EdgeS000G000082F03LogPositive q11EdgeS000G000082F03LogValue q11EdgeS000G000082F03LogK_exact q11EdgeS000G000082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F03LogArgument = N3.frac (1395422702032599982253018801157335588362201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (1395422702032599982253018801157335588362201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395422702032599982253018801157335588362200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F03LogPositive.lo = N3.frac (1952772734899) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G000082F03LogPositive.hi = N3.frac (488193183725) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G000082F03LogValue.lo = N3.frac (1952772734899) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G000082F03LogValue.hi = N3.frac (488193183725) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952772734899 : Int) * 549755813888 = (1952772734899 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G000082F03LogPositive.lo = q11EdgeS000G000082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (488193183725 : Int) * 137438953472 = (488193183725 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G000082F03LogPositive.hi = q11EdgeS000G000082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082F03AtanMagnitude : Rat := ((1181280098529955330149 : Rat) / 175640710000000000)
def q11EdgeS000G000082F03AtanReduced : Rat := ((175640710000000000 : Rat) / 1181280098529955330149)
def q11EdgeS000G000082F03AtanRatio : Rat := ((175640710000000000 : Rat) / 1181280098529955330149)
def q11EdgeS000G000082F03AtanDown : Rat := ((163482821 : Rat) / 1099511627776)
def q11EdgeS000G000082F03AtanUp : Rat := ((81741411 : Rat) / 549755813888)
def q11EdgeS000G000082F03AtanIndex : Nat := 0
theorem q11EdgeS000G000082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082F03AtanArgument = q11EdgeS000G000082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082F03AtanArgument = N3.frac (1181280098529955330149) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (1181280098529955330149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181280098529955330149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082F03AtanMagnitude = N3.frac (1181280098529955330149) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1181280098529955330149 : Int) * 175640710000000000 = (1181280098529955330149 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082F03AtanArgument = q11EdgeS000G000082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082F03AtanMagnitude = q11EdgeS000G000082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G000082F03AtanMagnitude = N3.frac (1181280098529955330149) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (1181280098529955330149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1181104457819955330148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (1181280098529955330149 : Int) = (175640710000000000 : Int) * 1 * (1181280098529955330149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082F03AtanMagnitude) = N3.frac (175640710000000000) (1181280098529955330149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082F03AtanReduced = N3.frac (175640710000000000) (1181280098529955330149) := rfl
  have hInt14 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 1181280098529955330149 = (175640710000000000 : Int) * 1181280098529955330149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082F03AtanMagnitude) = q11EdgeS000G000082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082F03AtanIndex_exact : atIdx q11EdgeS000G000082F03AtanReduced = q11EdgeS000G000082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G000082F03AtanReduced = N3.frac (175640710000000000) (1181280098529955330149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1181280098529955330149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1181280098529955330148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 1181280098529955330149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1179874972849955330148 rfl
  have hBridge13 : q11EdgeS000G000082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082F03AtanIndex]
theorem q11EdgeS000G000082F03AtanRatio_exact : (q11EdgeS000G000082F03AtanReduced - (q11EdgeS000G000082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082F03AtanReduced * ((q11EdgeS000G000082F03AtanIndex : Rat) / 4)) = q11EdgeS000G000082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G000082F03AtanReduced = N3.frac (175640710000000000) (1181280098529955330149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 1181280098529955330149) * (1181280098529955330149 : Int) = (175640710000000000 : Int) * 1181280098529955330149 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082F03AtanReduced - ((q11EdgeS000G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (1181280098529955330149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1181280098529955330149 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082F03AtanReduced * ((q11EdgeS000G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082F03AtanReduced * ((q11EdgeS000G000082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (1181280098529955330149 : Int) = (175640710000000000 : Int) * 1181280098529955330149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F03AtanReduced - ((q11EdgeS000G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F03AtanReduced * ((q11EdgeS000G000082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (1181280098529955330149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082F03AtanRatio = N3.frac (175640710000000000) (1181280098529955330149) := rfl
  have hInt35 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1181280098529955330149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 1181280098529955330149 = (175640710000000000 : Int) * 1181280098529955330149 := rfl
  have hBridge38 : ((q11EdgeS000G000082F03AtanReduced - ((q11EdgeS000G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F03AtanReduced * ((q11EdgeS000G000082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082F03AtanDown_exact : rdn q11EdgeS000G000082F03AtanRatio = q11EdgeS000G000082F03AtanDown := by
  have hBridge1 : q11EdgeS000G000082F03AtanRatio = N3.frac (175640710000000000) (1181280098529955330149) := rfl
  have hInt2 : 0 < (1181280098529955330149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (163482821 : Int) * 1181280098529955330149 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56997310583255129671 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((163482821 : Int)+1) * 1181280098529955330149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124282787946700200477 rfl
  have hBridge5 : (rdn q11EdgeS000G000082F03AtanRatio) = N3.frac (163482821) 1099511627776 := root129_rdn_cert (163482821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (163482821 : Int) * 1099511627776 = (163482821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082F03AtanRatio) = q11EdgeS000G000082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082F03AtanUp_exact : rup q11EdgeS000G000082F03AtanRatio = q11EdgeS000G000082F03AtanUp := by
  have hBridge1 : q11EdgeS000G000082F03AtanRatio = N3.frac (175640710000000000) (1181280098529955330149) := rfl
  have hInt2 : 0 < (1181280098529955330149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((163482822 : Int)-1) * 1181280098529955330149 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56997310583255129670 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (163482822 : Int) * 1181280098529955330149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1124282787946700200478 rfl
  have hBridge5 : (rup q11EdgeS000G000082F03AtanRatio) = N3.frac (163482822) 1099511627776 := root129_rup_cert (163482822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F03AtanUp = N3.frac (81741411) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (163482822 : Int) * 549755813888 = (81741411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082F03AtanRatio) = q11EdgeS000G000082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082F03AtanH0 : Rat := ((8947495761634798174553132245234048612494223516656811860470738119002449169392363004836950496992069959007424959813391289092893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G000082F03AtanH1 : Rat := ((2467064993763893917450591553503548745245012216180127796691457243724398783657305782054203824477218267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G000082F03AtanH2 : Rat := ((1224424996556216989490723917085138604309347426300603730866735191855519901293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G000082F03AtanH3 : Rat := ((144688659607849669757705432064631684332360148914895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G000082F03AtanH4 : Rat := ((13298183775221226062705567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G000082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F03AtanP1 : Rat := ((26726632762118041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G000082F03AtanP2 : Rat := ((714312898801121425559732417677681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G000082F03AtanP3 : Rat := ((19091178523501560623592271796452273345100013142921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G000082F03AtanP4 : Rat := ((510242917393661138924723009242639379509654366230151937629205537761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G000082F03AtanP5 : Rat := ((13637075072652113030923800585099367676488090274779824319522678698424659776764846201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G000082F03AtanP6 : Rat := ((364473097416207228339466095917554805512776125100644365658884465945816806294627690110246936372412241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G000082F03AtanH6_exact : hsum (-q11EdgeS000G000082F03AtanDown ^ 2) 6 0 = q11EdgeS000G000082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge8 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (-26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082F03AtanH5_exact : hsum (-q11EdgeS000G000082F03AtanDown ^ 2) 5 1 = q11EdgeS000G000082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge8 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (-26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-26726632762118041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH6)) = q11EdgeS000G000082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F03AtanDown ^ 2) 5 0 q11EdgeS000G000082F03AtanH6 q11EdgeS000G000082F03AtanH5 q11EdgeS000G000082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2972b8bb1162a7dc : q11EdgeS000G000082F03AtanH4 = N3.frac (13298183775221226062705567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanH4_exact : hsum (-q11EdgeS000G000082F03AtanDown ^ 2) 4 2 = q11EdgeS000G000082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge8 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (-26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F03AtanH4 = N3.frac (13298183775221226062705567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2972b8bb1162a7dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-26726632762118041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-26726632762118041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH5) = N3.frac (-26726632762118041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-26726632762118041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298183775221226062705567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH5)) = N3.frac (13298183775221226062705567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298183775221226062705567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298183775221226062705567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH5)) = q11EdgeS000G000082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F03AtanDown ^ 2) 4 1 q11EdgeS000G000082F03AtanH5 q11EdgeS000G000082F03AtanH4 q11EdgeS000G000082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c61b3bb992a0485b : q11EdgeS000G000082F03AtanH3 = N3.frac (144688659607849669757705432064631684332360148914895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanH3_exact : hsum (-q11EdgeS000G000082F03AtanDown ^ 2) 3 3 = q11EdgeS000G000082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge8 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (-26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F03AtanH3 = N3.frac (144688659607849669757705432064631684332360148914895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c61b3bb992a0485b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F03AtanH4 = N3.frac (13298183775221226062705567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2972b8bb1162a7dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-26726632762118041 : Int) * (13298183775221226062705567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-355415674163494195196325762087653881834247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH4) = N3.frac (-355415674163494195196325762087653881834247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-355415674163494195196325762087653881834247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688659607849669757705432064631684332360148914895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH4)) = N3.frac (144688659607849669757705432064631684332360148914895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688659607849669757705432064631684332360148914895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688659607849669757705432064631684332360148914895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH4)) = q11EdgeS000G000082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F03AtanDown ^ 2) 3 2 q11EdgeS000G000082F03AtanH4 q11EdgeS000G000082F03AtanH3 q11EdgeS000G000082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6b182e9fb944d02 : q11EdgeS000G000082F03AtanH2 = N3.frac (1224424996556216989490723917085138604309347426300603730866735191855519901293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanH2_exact : hsum (-q11EdgeS000G000082F03AtanDown ^ 2) 2 4 = q11EdgeS000G000082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge8 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (-26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F03AtanH2 = N3.frac (1224424996556216989490723917085138604309347426300603730866735191855519901293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6b182e9fb944d02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F03AtanH3 = N3.frac (144688659607849669757705432064631684332360148914895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c61b3bb992a0485b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-26726632762118041 : Int) * (144688659607849669757705432064631684332360148914895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3867040670182100250185940785431819782846840041422307581128053120695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH3) = N3.frac (-3867040670182100250185940785431819782846840041422307581128053120695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3867040670182100250185940785431819782846840041422307581128053120695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224424996556216989490723917085138604309347426300603730866735191855519901293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH3)) = N3.frac (1224424996556216989490723917085138604309347426300603730866735191855519901293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224424996556216989490723917085138604309347426300603730866735191855519901293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224424996556216989490723917085138604309347426300603730866735191855519901293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH3)) = q11EdgeS000G000082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F03AtanDown ^ 2) 2 3 q11EdgeS000G000082F03AtanH3 q11EdgeS000G000082F03AtanH2 q11EdgeS000G000082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7bcbf843bcd75e59 : q11EdgeS000G000082F03AtanH1 = N3.frac (2467064993763893917450591553503548745245012216180127796691457243724398783657305782054203824477218267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanH1_exact : hsum (-q11EdgeS000G000082F03AtanDown ^ 2) 1 5 = q11EdgeS000G000082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge8 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (-26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F03AtanH1 = N3.frac (2467064993763893917450591553503548745245012216180127796691457243724398783657305782054203824477218267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7bcbf843bcd75e59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F03AtanH2 = N3.frac (1224424996556216989490723917085138604309347426300603730866735191855519901293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6b182e9fb944d02
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26726632762118041 : Int) * (1224424996556216989490723917085138604309347426300603730866735191855519901293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-32724757227715658517122283947121111507141806152597375813310264999619334053222317385934527013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH2) = N3.frac (-32724757227715658517122283947121111507141806152597375813310264999619334053222317385934527013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-32724757227715658517122283947121111507141806152597375813310264999619334053222317385934527013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467064993763893917450591553503548745245012216180127796691457243724398783657305782054203824477218267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH2)) = N3.frac (2467064993763893917450591553503548745245012216180127796691457243724398783657305782054203824477218267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467064993763893917450591553503548745245012216180127796691457243724398783657305782054203824477218267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467064993763893917450591553503548745245012216180127796691457243724398783657305782054203824477218267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH2)) = q11EdgeS000G000082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F03AtanDown ^ 2) 1 4 q11EdgeS000G000082F03AtanH2 q11EdgeS000G000082F03AtanH1 q11EdgeS000G000082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b9d97d181a2b9468 : q11EdgeS000G000082F03AtanH0 = N3.frac (8947495761634798174553132245234048612494223516656811860470738119002449169392363004836950496992069959007424959813391289092893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanH0_exact : hsum (-q11EdgeS000G000082F03AtanDown ^ 2) 0 6 = q11EdgeS000G000082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge8 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (-26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F03AtanH0 = N3.frac (8947495761634798174553132245234048612494223516656811860470738119002449169392363004836950496992069959007424959813391289092893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9d97d181a2b9468
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F03AtanH1 = N3.frac (2467064993763893917450591553503548745245012216180127796691457243724398783657305782054203824477218267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7bcbf843bcd75e59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26726632762118041 : Int) * (2467064993763893917450591553503548745245012216180127796691457243724398783657305782054203824477218267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-65936340088604627685756387532058207055496447611487496551410894840895991734554770652123607626917979531072178775454947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH1) = N3.frac (-65936340088604627685756387532058207055496447611487496551410894840895991734554770652123607626917979531072178775454947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-65936340088604627685756387532058207055496447611487496551410894840895991734554770652123607626917979531072178775454947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947495761634798174553132245234048612494223516656811860470738119002449169392363004836950496992069959007424959813391289092893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH1)) = N3.frac (8947495761634798174553132245234048612494223516656811860470738119002449169392363004836950496992069959007424959813391289092893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947495761634798174553132245234048612494223516656811860470738119002449169392363004836950496992069959007424959813391289092893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947495761634798174553132245234048612494223516656811860470738119002449169392363004836950496992069959007424959813391289092893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F03AtanDown ^ 2)) * q11EdgeS000G000082F03AtanH1)) = q11EdgeS000G000082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F03AtanDown ^ 2) 0 5 q11EdgeS000G000082F03AtanH1 q11EdgeS000G000082F03AtanH0 q11EdgeS000G000082F03AtanH1_exact hBridge33
theorem q11EdgeS000G000082F03AtanP0_exact : (q11EdgeS000G000082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0fb92e9fc544114e : q11EdgeS000G000082F03AtanP1 = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanP1_exact : (q11EdgeS000G000082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G000082F03AtanP1 = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fb92e9fc544114e
  have hBridge2 : q11EdgeS000G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge10 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (26726632762118041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F03AtanP0 * (q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26726632762118041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (26726632762118041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F03AtanP0 * (q11EdgeS000G000082F03AtanDown ^ 2)) = q11EdgeS000G000082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03AtanDown ^ 2) 0 q11EdgeS000G000082F03AtanP0 q11EdgeS000G000082F03AtanP1 q11EdgeS000G000082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9f46d155ec41f60 : q11EdgeS000G000082F03AtanP2 = N3.frac (714312898801121425559732417677681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanP2_exact : (q11EdgeS000G000082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G000082F03AtanP2 = N3.frac (714312898801121425559732417677681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9f46d155ec41f60
  have hBridge2 : q11EdgeS000G000082F03AtanP1 = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fb92e9fc544114e
  have hBridge3 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge10 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26726632762118041 : Int) * (26726632762118041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (714312898801121425559732417677681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F03AtanP1 * (q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (714312898801121425559732417677681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (714312898801121425559732417677681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (714312898801121425559732417677681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F03AtanP1 * (q11EdgeS000G000082F03AtanDown ^ 2)) = q11EdgeS000G000082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03AtanDown ^ 2) 1 q11EdgeS000G000082F03AtanP1 q11EdgeS000G000082F03AtanP2 q11EdgeS000G000082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bd9da0f4af7e3be8 : q11EdgeS000G000082F03AtanP3 = N3.frac (19091178523501560623592271796452273345100013142921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanP3_exact : (q11EdgeS000G000082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G000082F03AtanP3 = N3.frac (19091178523501560623592271796452273345100013142921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd9da0f4af7e3be8
  have hBridge2 : q11EdgeS000G000082F03AtanP2 = N3.frac (714312898801121425559732417677681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9f46d155ec41f60
  have hBridge3 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge10 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (714312898801121425559732417677681 : Int) * (26726632762118041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (19091178523501560623592271796452273345100013142921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F03AtanP2 * (q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (19091178523501560623592271796452273345100013142921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19091178523501560623592271796452273345100013142921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (19091178523501560623592271796452273345100013142921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F03AtanP2 * (q11EdgeS000G000082F03AtanDown ^ 2)) = q11EdgeS000G000082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03AtanDown ^ 2) 2 q11EdgeS000G000082F03AtanP2 q11EdgeS000G000082F03AtanP3 q11EdgeS000G000082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f2717e23644407f : q11EdgeS000G000082F03AtanP4 = N3.frac (510242917393661138924723009242639379509654366230151937629205537761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanP4_exact : (q11EdgeS000G000082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G000082F03AtanP4 = N3.frac (510242917393661138924723009242639379509654366230151937629205537761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f2717e23644407f
  have hBridge2 : q11EdgeS000G000082F03AtanP3 = N3.frac (19091178523501560623592271796452273345100013142921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd9da0f4af7e3be8
  have hBridge3 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge10 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19091178523501560623592271796452273345100013142921 : Int) * (26726632762118041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (510242917393661138924723009242639379509654366230151937629205537761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F03AtanP3 * (q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (510242917393661138924723009242639379509654366230151937629205537761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (510242917393661138924723009242639379509654366230151937629205537761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (510242917393661138924723009242639379509654366230151937629205537761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F03AtanP3 * (q11EdgeS000G000082F03AtanDown ^ 2)) = q11EdgeS000G000082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03AtanDown ^ 2) 3 q11EdgeS000G000082F03AtanP3 q11EdgeS000G000082F03AtanP4 q11EdgeS000G000082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_805bbc9d93d3e496 : q11EdgeS000G000082F03AtanP5 = N3.frac (13637075072652113030923800585099367676488090274779824319522678698424659776764846201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanP5_exact : (q11EdgeS000G000082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G000082F03AtanP5 = N3.frac (13637075072652113030923800585099367676488090274779824319522678698424659776764846201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_805bbc9d93d3e496
  have hBridge2 : q11EdgeS000G000082F03AtanP4 = N3.frac (510242917393661138924723009242639379509654366230151937629205537761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f2717e23644407f
  have hBridge3 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge10 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (510242917393661138924723009242639379509654366230151937629205537761 : Int) * (26726632762118041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13637075072652113030923800585099367676488090274779824319522678698424659776764846201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F03AtanP4 * (q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (13637075072652113030923800585099367676488090274779824319522678698424659776764846201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13637075072652113030923800585099367676488090274779824319522678698424659776764846201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13637075072652113030923800585099367676488090274779824319522678698424659776764846201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F03AtanP4 * (q11EdgeS000G000082F03AtanDown ^ 2)) = q11EdgeS000G000082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03AtanDown ^ 2) 4 q11EdgeS000G000082F03AtanP4 q11EdgeS000G000082F03AtanP5 q11EdgeS000G000082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3abeff0a1973e55f : q11EdgeS000G000082F03AtanP6 = N3.frac (364473097416207228339466095917554805512776125100644365658884465945816806294627690110246936372412241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanP6_exact : (q11EdgeS000G000082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G000082F03AtanP6 = N3.frac (364473097416207228339466095917554805512776125100644365658884465945816806294627690110246936372412241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3abeff0a1973e55f
  have hBridge2 : q11EdgeS000G000082F03AtanP5 = N3.frac (13637075072652113030923800585099367676488090274779824319522678698424659776764846201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_805bbc9d93d3e496
  have hBridge3 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (163482821 : Int) * (163482821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26726632762118041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F03AtanDown ^ 2) = (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanDown) := pow_two q11EdgeS000G000082F03AtanDown
  have hBridge10 : (q11EdgeS000G000082F03AtanDown ^ 2) = N3.frac (26726632762118041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13637075072652113030923800585099367676488090274779824319522678698424659776764846201 : Int) * (26726632762118041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (364473097416207228339466095917554805512776125100644365658884465945816806294627690110246936372412241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F03AtanP5 * (q11EdgeS000G000082F03AtanDown ^ 2)) = N3.frac (364473097416207228339466095917554805512776125100644365658884465945816806294627690110246936372412241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (364473097416207228339466095917554805512776125100644365658884465945816806294627690110246936372412241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (364473097416207228339466095917554805512776125100644365658884465945816806294627690110246936372412241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F03AtanP5 * (q11EdgeS000G000082F03AtanDown ^ 2)) = q11EdgeS000G000082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F03AtanDown ^ 2) 5 q11EdgeS000G000082F03AtanP5 q11EdgeS000G000082F03AtanP6 q11EdgeS000G000082F03AtanP5_exact hBridge19
def q11EdgeS000G000082F03AtanSeries : QI := ⟨((22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Rat) / (45045 * 2 ^ 520)), ((22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G000082F03AtanShifted : QI := ⟨((22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Rat) / (45045 * 2 ^ 520)), ((22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G000082F03AtanPositive : QI := ⟨((4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G000082F03AtanValue : QI := ⟨((863472671679 : Rat) / 549755813888), ((13491760495 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_aaf3c506f1c031d8 : q11EdgeS000G000082F03AtanSeries.lo = N3.frac (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2edfec031a0b19fc : q11EdgeS000G000082F03AtanSeries.hi = N3.frac (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanSeries_exact : atser q11EdgeS000G000082F03AtanRatio = q11EdgeS000G000082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082F03AtanRatio q11EdgeS000G000082F03AtanDown q11EdgeS000G000082F03AtanUp q11EdgeS000G000082F03AtanH0 q11EdgeS000G000082F03AtanP6 q11EdgeS000G000082F03AtanSeries
    q11EdgeS000G000082F03AtanDown_exact q11EdgeS000G000082F03AtanUp_exact q11EdgeS000G000082F03AtanH0_exact q11EdgeS000G000082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F03AtanDown = N3.frac (163482821) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082F03AtanUp = N3.frac (81741411) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082F03AtanH0 = N3.frac (8947495761634798174553132245234048612494223516656811860470738119002449169392363004836950496992069959007424959813391289092893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9d97d181a2b9468
  have hBridge7 : q11EdgeS000G000082F03AtanP6 = N3.frac (364473097416207228339466095917554805512776125100644365658884465945816806294627690110246936372412241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3abeff0a1973e55f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (163482821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163482821 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (163482821 : Int) * (8947495761634798174553132245234048612494223516656811860470738119002449169392363004836950496992069959007424959813391289092893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1462761847997600377341596473836926072421691506707596091816014655646754096121370359886781312285615611527888192376104841517732678691153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanH0) = N3.frac (1462761847997600377341596473836926072421691506707596091816014655646754096121370359886781312285615611527888192376104841517732678691153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (163482821 : Int) * (364473097416207228339466095917554805512776125100644365658884465945816806294627690110246936372412241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (59585090144209368809527062994458443027334992472902249815669956205900564642256291923936970164769459733611861 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanP6) = N3.frac (59585090144209368809527062994458443027334992472902249815669956205900564642256291923936970164769459733611861) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (59585090144209368809527062994458443027334992472902249815669956205900564642256291923936970164769459733611861 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (59585090144209368809527062994458443027334992472902249815669956205900564642256291923936970164769459733611861 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanP6) / (13 : Rat)) = N3.frac (59585090144209368809527062994458443027334992472902249815669956205900564642256291923936970164769459733611861) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1462761847997600377341596473836926072421691506707596091816014655646754096121370359886781312285615611527888192376104841517732678691153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (59585090144209368809527062994458443027334992472902249815669956205900564642256291923936970164769459733611861 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanH0) - ((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanP6) / (13 : Rat))) = N3.frac (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1462761847997600377341596473836926072421691506707596091816014655646754096121370359886781312285615611527888192376104841517732678691153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (59585090144209368809527062994458443027334992472902249815669956205900564642256291923936970164769459733611861 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (22988817357889612497304979079539026627211669618958538097404610425974060619344742847060146689055479859501262884200172717287743459288230471016820278842298690429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanH0) + ((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanP6) / (13 : Rat))) = N3.frac (22988817357889612497304979079539026627211669618958538097404610425974060619344742847060146689055479859501262884200172717287743459288230471016820278842298690429) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81741411 : Int) * 1099511627776 - (163482821 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G000082F03AtanUp - q11EdgeS000G000082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((22988817357889612497304979079539026627211669618958538097404610425974060619344742847060146689055479859501262884200172717287743459288230471016820278842298690429 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanH0) + ((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F03AtanUp - q11EdgeS000G000082F03AtanDown)) = N3.frac (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082F03AtanSeries.lo = N3.frac (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf3c506f1c031d8
  have hBridge52 : q11EdgeS000G000082F03AtanSeries.hi = N3.frac (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2edfec031a0b19fc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanH0) - ((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanP6) / (13 : Rat))) = q11EdgeS000G000082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanH0) + ((q11EdgeS000G000082F03AtanDown * q11EdgeS000G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F03AtanUp - q11EdgeS000G000082F03AtanDown)) = q11EdgeS000G000082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_01bfe467638a7523 : q11EdgeS000G000082F03AtanShifted.lo = N3.frac (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b59051692b2d48e : q11EdgeS000G000082F03AtanShifted.hi = N3.frac (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanShifted_exact : atanS q11EdgeS000G000082F03AtanReduced = q11EdgeS000G000082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082F03AtanReduced q11EdgeS000G000082F03AtanRatio q11EdgeS000G000082F03AtanIndex q11EdgeS000G000082F03AtanSeries q11EdgeS000G000082F03AtanShifted
    q11EdgeS000G000082F03AtanIndex_exact q11EdgeS000G000082F03AtanRatio_exact q11EdgeS000G000082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F03AtanSeries.lo = N3.frac (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf3c506f1c031d8
  have hBridge5 : q11EdgeS000G000082F03AtanSeries.hi = N3.frac (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2edfec031a0b19fc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082F03AtanSeries.lo) = N3.frac (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082F03AtanSeries.hi) = N3.frac (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082F03AtanShifted.lo = N3.frac (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01bfe467638a7523
  have hBridge17 : q11EdgeS000G000082F03AtanShifted.hi = N3.frac (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b59051692b2d48e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082F03AtanSeries.lo) = q11EdgeS000G000082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082F03AtanSeries.hi) = q11EdgeS000G000082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a12bf608845a589c : q11EdgeS000G000082F03AtanPositive.lo = N3.frac (4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebb4dd25d915045f : q11EdgeS000G000082F03AtanPositive.hi = N3.frac (4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F03AtanPositive_exact : atanP q11EdgeS000G000082F03AtanMagnitude = q11EdgeS000G000082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082F03AtanMagnitude q11EdgeS000G000082F03AtanReduced q11EdgeS000G000082F03AtanShifted q11EdgeS000G000082F03AtanPositive
    q11EdgeS000G000082F03AtanReduced_exact q11EdgeS000G000082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F03AtanMagnitude = N3.frac (1181280098529955330149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (1181280098529955330149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1181104457819955330148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082F03AtanShifted.lo = N3.frac (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01bfe467638a7523
  have hBridge24 : q11EdgeS000G000082F03AtanShifted.hi = N3.frac (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b59051692b2d48e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (22988817498508775946288849142123073843244845861404141433748235916424785865669612822196489047374668271996258725094576829651504787613684535490361090464139668349 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F03AtanShifted.hi) = N3.frac (4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (22988817357889612497304979079539026627211669618545613422705239500124038072793145836880715191218267268278670087693281804316907356255347267774967922888368493699 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F03AtanShifted.lo) = N3.frac (4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082F03AtanPositive.lo = N3.frac (4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a12bf608845a589c
  have hBridge46 : q11EdgeS000G000082F03AtanPositive.hi = N3.frac (4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb4dd25d915045f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F03AtanShifted.hi) = q11EdgeS000G000082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F03AtanShifted.lo) = q11EdgeS000G000082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082F03AtanValue_exact : atanI q11EdgeS000G000082F03AtanArgument = q11EdgeS000G000082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082F03AtanArgument q11EdgeS000G000082F03AtanMagnitude q11EdgeS000G000082F03AtanPositive q11EdgeS000G000082F03AtanValue
    q11EdgeS000G000082F03AtanMagnitude_exact q11EdgeS000G000082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F03AtanArgument = N3.frac (1181280098529955330149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (1181280098529955330149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181280098529955330149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F03AtanPositive.lo = N3.frac (4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a12bf608845a589c
  have hBridge10 : q11EdgeS000G000082F03AtanPositive.hi = N3.frac (4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb4dd25d915045f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1726945343358 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 68335929743424659559492378366026602701576456323052352194280066311979766817732424213580408008663128674097509632366932769607532270236152750688706301094672320112748749737951232 rfl
  have hInt13 : (4631836118795841818094006856349635266301901332419460946697304614521298165603601600418758762609599993256624987339976377228037902708271536487588922252121301594422138823138186807 : Int) * 1099511627776 < ((1726945343358 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2880661668910209551135390219505957473530396362957144716651217127205827170363238882280757618167743926503136304098151935202596294151951997851054964204174166079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G000082F03AtanPositive.lo) = N3.frac (1726945343358) 1099511627776 := root129_rdn_cert (1726945343358 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1726945343360 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 68335945955710409575354863462083169007440341019844239065949110189320296012668481166877158091434574401878795377008075080039600690680031828202930859732887225878453218101428223 rfl
  have hInt17 : (4631836118798523915800268412909465785668059483664185447767151669558866996631744729448659270643286153214002789925032478952618960796534694816473443603767607855980547422246562249 : Int) * 1099511627776 ≤ (1726945343360 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2880661652697923801119527734409900907224532478260352829779548083328486641168302825327460868084972480775355018353510792892164225731508118773540739645535951174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G000082F03AtanPositive.hi) = N3.frac (1726945343360) 1099511627776 := root129_rup_cert (1726945343360 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082F03AtanValue.lo = N3.frac (863472671679) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G000082F03AtanValue.hi = N3.frac (13491760495) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726945343358 : Int) * 549755813888 = (863472671679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082F03AtanPositive.lo) = q11EdgeS000G000082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726945343360 : Int) * 8589934592 = (13491760495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082F03AtanPositive.hi) = q11EdgeS000G000082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082F03 : EV := ⟨⟨((5041217691597 : Rat) / 1099511627776), ((1260304422901 : Rat) / 274877906944)⟩, ⟨((1952772734899 : Rat) / 1099511627776), ((488193183725 : Rat) / 274877906944)⟩, ⟨((863472671679 : Rat) / 549755813888), ((13491760495 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS000G000082F03AtU_exact : edge q11EdgeS000G000082F03U q11EdgeS000G000082Y = q11EdgeS000G000082F03 := by
  refine q11Edge082_exact q11EdgeS000G000082F03U q11EdgeS000G000082Y q11EdgeS000G000082F03LogArgument q11EdgeS000G000082F03AtanArgument q11EdgeS000G000082F03LogValue q11EdgeS000G000082F03AtanValue q11EdgeS000G000082F03
    q11EdgeS000G000082F03LogArgument_exact q11EdgeS000G000082F03AtanArgument_exact q11EdgeS000G000082F03LogValue_exact q11EdgeS000G000082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F03U = N3.frac (1181280098529955330149) (200000029413683005000) := rfl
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
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (1181280098529955330149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181280098529955330149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082F03LogValue.lo = N3.frac (1952772734899) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G000082F03LogValue.hi = N3.frac (488193183725) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952772734899 : Int) * (1099511627776 : Int) = (1952772734899 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.lo) = N3.frac (1952772734899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (488193183725 : Int) * (274877906944 : Int) = (488193183725 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.hi) = N3.frac (488193183725) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082F03AtanValue.lo = N3.frac (863472671679) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G000082F03AtanValue.hi = N3.frac (13491760495) (8589934592) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952772734899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853261107123 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.lo) - (1 : Rat)) = N3.frac (853261107123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1181280098529955330149 : Int) * (853261107123 : Int) * (219902357895886479714817146880000 : Int) = (1007940364694036209782670720551327 : Int) * 200000029413683005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.lo) - (1 : Rat))) = N3.frac (1007940364694036209782670720551327) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (863472671679 : Int) * (171798717106161312277200896 : Int) = (236970239248900706390625 : Int) * 40000005882736601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082F03AtanValue.lo) = N3.frac (236970239248900706390625) (171798717106161312277200896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1007940364694036209782670720551327 : Int) * 171798717106161312277200896 + (236970239248900706390625 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (1008243686600274802686850720551327 : Int) * 219902357895886479714817146880000 * 171798717106161312277200896 := rfl
  have hBridge57 : ((q11EdgeS000G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F03AtanValue.lo)) = N3.frac (1008243686600274802686850720551327) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((488193183725 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (213315276781 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.hi) - (1 : Rat)) = N3.frac (213315276781) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (54975589473971619928704286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1181280098529955330149 : Int) * (213315276781 : Int) * (54975589473971619928704286720000 : Int) = (251985091173804372470300168970369 : Int) * 200000029413683005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.hi) - (1 : Rat))) = N3.frac (251985091173804372470300168970369) (54975589473971619928704286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2684354954783770504331264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (13491760495 : Int) * (2684354954783770504331264 : Int) = (3702659988268361640625 : Int) * 40000005882736601 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082F03AtanValue.hi) = N3.frac (3702659988268361640625) (2684354954783770504331264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (54975589473971619928704286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2684354954783770504331264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (54975589473971619928704286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((251985091173804372470300168970369 : Int) * 2684354954783770504331264 + (3702659988268361640625 : Int) * 54975589473971619928704286720000) * (54975589473971619928704286720000 : Int) = (252060921650364108516700168970369 : Int) * 54975589473971619928704286720000 * 2684354954783770504331264 := rfl
  have hBridge77 : ((q11EdgeS000G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F03AtanValue.hi)) = N3.frac (252060921650364108516700168970369) (54975589473971619928704286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5041217691597 : Int) * 219902357895886479714817146880000 ≤ (1008243686600274802686850720551327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105182421243390073160755159498752 rfl
  have hInt80 : (1008243686600274802686850720551327 : Int) * 1099511627776 < ((5041217691597 : Int)+1) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114719936652496406554061987381247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F03AtanValue.lo))) = N3.frac (5041217691597) 1099511627776 := root129_rdn_cert (5041217691597 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (54975589473971619928704286720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5041217691604 : Int)-1) * 54975589473971619928704286720000 < (252060921650364108516700168970369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21246428967011927335616689209343 rfl
  have hInt84 : (252060921650364108516700168970369 : Int) * 1099511627776 ≤ (5041217691604 : Int) * 54975589473971619928704286720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33729160506959692593087597510656 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F03AtanValue.hi))) = N3.frac (5041217691604) 1099511627776 := root129_rup_cert (5041217691604 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082F03.g.lo = N3.frac (5041217691597) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5041217691597 : Int) * 1099511627776 = (5041217691597 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F03AtanValue.lo))) = q11EdgeS000G000082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082F03.g.hi = N3.frac (1260304422901) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5041217691604 : Int) * 274877906944 = (1260304422901 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F03AtanValue.hi))) = q11EdgeS000G000082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082F03.l.lo = N3.frac (1952772734899) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952772734899 : Int) * 1099511627776 = (1952772734899 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.lo) = q11EdgeS000G000082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082F03.l.hi = N3.frac (488193183725) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (488193183725 : Int) * 274877906944 = (488193183725 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F03LogValue.hi) = q11EdgeS000G000082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082F03.a.lo = N3.frac (863472671679) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (863472671679 : Int) * 549755813888 = (863472671679 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G000082F03AtanValue.lo = q11EdgeS000G000082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082F03.a.hi = N3.frac (13491760495) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (13491760495 : Int) * 8589934592 = (13491760495 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS000G000082F03AtanValue.hi = q11EdgeS000G000082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082F03_exact : edge (q11EdgeS000G000082X + frequencyEdge 3) q11EdgeS000G000082Y = q11EdgeS000G000082F03 := by
  rw [q11EdgeS000G000082F03U_exact]
  exact q11EdgeS000G000082F03AtU_exact

end Li2Lean.P0.Q11Data
end
