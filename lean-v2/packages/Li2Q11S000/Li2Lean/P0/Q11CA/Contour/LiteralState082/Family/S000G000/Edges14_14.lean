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
def q11EdgeS000G000082E0U : Rat := ((481279995582064812649 : Rat) / 200000029413683005000)
def q11EdgeS000G000082E0LogArgument : Rat := ((231630464997131334885672759634115470397201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082E0AtanArgument : Rat := ((481279995582064812649 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082E0U_exact : q11EdgeS000G000082X = q11EdgeS000G000082E0U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082E0U = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481279995582064812649 : Int) * 200000029413683005000 = (481279995582064812649 : Int) * 200000029413683005000 := rfl
  have hBridge6 : q11EdgeS000G000082X = q11EdgeS000G000082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G000082E0LogArgument_exact : q11EdgeS000G000082E0U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082E0LogArgument := by
  have hBridge1 : q11EdgeS000G000082E0U = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481279995582064812649 : Int) * (481279995582064812649 : Int) * (40000011765474067164747918625830025000000 : Int) = (231630434147472325581572759634115470397201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082E0U * q11EdgeS000G000082E0U) = N3.frac (231630434147472325581572759634115470397201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0U ^ 2) = (q11EdgeS000G000082E0U * q11EdgeS000G000082E0U) := pow_two q11EdgeS000G000082E0U
  have hBridge8 : (q11EdgeS000G000082E0U ^ 2) = N3.frac (231630434147472325581572759634115470397201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((231630434147472325581572759634115470397201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (231630464997131334885672759634115470397201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082E0U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (231630464997131334885672759634115470397201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082E0LogArgument = N3.frac (231630464997131334885672759634115470397201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231630464997131334885672759634115470397201 : Int) * 40000011765474067164747918625830025000000 = (231630464997131334885672759634115470397201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082E0U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082E0AtanArgument_exact : q11EdgeS000G000082E0U / q11EdgeS000G000082Y = q11EdgeS000G000082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G000082E0U = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481279995582064812649 : Int) * 40000005882736601 * (175640710000000000 : Int) = (481279995582064812649 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082E0U / q11EdgeS000G000082Y) = N3.frac (481279995582064812649) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082E0AtanArgument = N3.frac (481279995582064812649) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (481279995582064812649 : Int) * 175640710000000000 = (481279995582064812649 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082E0U / q11EdgeS000G000082Y) = q11EdgeS000G000082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082E0LogK : Int := 3
def q11EdgeS000G000082E0LogDown : Rat := ((795875983439 : Rat) / 1099511627776)
def q11EdgeS000G000082E0LogUp : Rat := ((49742248965 : Rat) / 68719476736)
def q11EdgeS000G000082E0LogY : Rat := ((-303635644337 : Rat) / 1895387611215)
theorem q11EdgeS000G000082E0LogK_exact : logRed q11EdgeS000G000082E0LogArgument = q11EdgeS000G000082E0LogK := by
  have hBridge1 : q11EdgeS000G000082E0LogArgument = N3.frac (231630464997131334885672759634115470397201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7120029645789170595282772508373899442801 : Int) * 231630464997131334885672759634115470397201 + (-41230382313812800095981229463540621240162 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082E0LogArgument.num = (231630464997131334885672759634115470397201 : Int) ∧ q11EdgeS000G000082E0LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (7120029645789170595282772508373899442801) (-41230382313812800095981229463540621240162) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 231630464997131334885672759634115470397201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (231630464997131334885672759634115470397201 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 231630464997131334885672759634115470397201 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40000011765474067164747918625830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40000011765474067164747918625830025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40000011765474067164747918625830025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (320000094123792537317983349006640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231630464997131334885672759634115470397201 : Int) * 1 * (320000094123792537317983349006640200000000 : Int) = (231630464997131334885672759634115470397201 : Int) * 40000011765474067164747918625830025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082E0LogArgument / pow2z (3 : Int)) = N3.frac (231630464997131334885672759634115470397201) (320000094123792537317983349006640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (320000094123792537317983349006640200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320000094123792537317983349006640199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (231630464997131334885672759634115470397201 : Int) * 3 ≤ (4 : Int) * 320000094123792537317983349006640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585108981503776144614915117124214388808397 rfl
  have hBridge42 : (q11EdgeS000G000082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (320000094123792537317983349006640200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320000094123792537317983349006640199999999 rfl
  have hInt45 : (2 : Int) * 320000094123792537317983349006640200000000 ≤ (231630464997131334885672759634115470397201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54891206743808930021051580889066011191603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G000082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 231630464997131334885672759634115470397201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G000082E0LogDown_exact : rdn (q11EdgeS000G000082E0LogArgument / pow2z q11EdgeS000G000082E0LogK) = q11EdgeS000G000082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E0LogArgument = N3.frac (231630464997131334885672759634115470397201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320000094123792537317983349006640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231630464997131334885672759634115470397201 : Int) * 1 * (320000094123792537317983349006640200000000 : Int) = (231630464997131334885672759634115470397201 : Int) * 40000011765474067164747918625830025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E0LogArgument / pow2z q11EdgeS000G000082E0LogK) = N3.frac (231630464997131334885672759634115470397201) (320000094123792537317983349006640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320000094123792537317983349006640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795875983439 : Int) * 320000094123792537317983349006640200000000 ≤ (231630464997131334885672759634115470397201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161714544242725455281754122138764984254976 rfl
  have hInt18 : (231630464997131334885672759634115470397201 : Int) * 1099511627776 < ((795875983439 : Int)+1) * 320000094123792537317983349006640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158285549881067082036229226867875215745023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082E0LogArgument / pow2z q11EdgeS000G000082E0LogK)) = N3.frac (795875983439) 1099511627776 := root129_rdn_cert (795875983439 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082E0LogDown = N3.frac (795875983439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795875983439 : Int) * 1099511627776 = (795875983439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082E0LogArgument / pow2z q11EdgeS000G000082E0LogK)) = q11EdgeS000G000082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082E0LogUp_exact : rup (q11EdgeS000G000082E0LogArgument / pow2z q11EdgeS000G000082E0LogK) = q11EdgeS000G000082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E0LogArgument = N3.frac (231630464997131334885672759634115470397201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320000094123792537317983349006640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231630464997131334885672759634115470397201 : Int) * 1 * (320000094123792537317983349006640200000000 : Int) = (231630464997131334885672759634115470397201 : Int) * 40000011765474067164747918625830025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E0LogArgument / pow2z q11EdgeS000G000082E0LogK) = N3.frac (231630464997131334885672759634115470397201) (320000094123792537317983349006640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320000094123792537317983349006640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795875983440 : Int)-1) * 320000094123792537317983349006640200000000 < (231630464997131334885672759634115470397201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161714544242725455281754122138764984254975 rfl
  have hInt18 : (231630464997131334885672759634115470397201 : Int) * 1099511627776 ≤ (795875983440 : Int) * 320000094123792537317983349006640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158285549881067082036229226867875215745024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082E0LogArgument / pow2z q11EdgeS000G000082E0LogK)) = N3.frac (795875983440) 1099511627776 := root129_rup_cert (795875983440 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082E0LogUp = N3.frac (49742248965) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795875983440 : Int) * 68719476736 = (49742248965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082E0LogArgument / pow2z q11EdgeS000G000082E0LogK)) = q11EdgeS000G000082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082E0LogY_exact : logCoordinate q11EdgeS000G000082E0LogDown = q11EdgeS000G000082E0LogY := by
  have hBridge1 : q11EdgeS000G000082E0LogDown = N3.frac (795875983439) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795875983439 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303635644337 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082E0LogDown - (1 : Rat)) = N3.frac (-303635644337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795875983439 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895387611215 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082E0LogDown + (1 : Rat)) = N3.frac (1895387611215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303635644337 : Int) * 1099511627776 * (1895387611215 : Int) = (-303635644337 : Int) * 1099511627776 * (1895387611215 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082E0LogDown - (1 : Rat)) / (q11EdgeS000G000082E0LogDown + (1 : Rat))) = N3.frac (-303635644337) (1895387611215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082E0LogDown = ((q11EdgeS000G000082E0LogDown - (1 : Rat)) / (q11EdgeS000G000082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082E0LogDown = N3.frac (-303635644337) (1895387611215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt23 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303635644337 : Int) * 1895387611215 = (-303635644337 : Int) * 1895387611215 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082E0LogDown = q11EdgeS000G000082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082E0LogH0 : Rat := ((2213140064001463292346879528236588075163742545575187945208214713164996199496622389100529620705882972690424570553208236513708 : Rat) / 2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625)
def q11EdgeS000G000082E0LogH1 : Rat := ((206773029645377277774035160804731768541471775686845611921511849895181320622103152918477459243021907 : Rat) / 610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625)
def q11EdgeS000G000082E0LogH2 : Rat := ((34636804648828853567621267091428990271530290488349245372681272464423960928 : Rat) / 170004202086292855621870466206977179699269747041583684176096094631651765625)
def q11EdgeS000G000082E0LogH3 : Rat := ((6898063448906969067697780063009518950086037053787 : Rat) / 47322053363431208769498227142211685822963042585625)
def q11EdgeS000G000082E0LogH4 : Rat := ((1494340281660290754557948 : Rat) / 13172478721406781310512825)
def q11EdgeS000G000082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082E0LogP1 : Rat := ((92194604511945160169569 : Rat) / 3592494196747303993776225)
def q11EdgeS000G000082E0LogP2 : Rat := ((8499845101113978885187820632397657700833645761 : Rat) / 12906014553663056937135880129694096133535375250625)
def q11EdgeS000G000082E0LogP3 : Rat := ((783639857509997803890574921391828371542442052905224975171127238047009 : Rat) / 46364782387170778805964672601902867190709931011341004775298934899541390625)
def q11EdgeS000G000082E0LogP4 : Rat := ((72247366742931305938775268520572563782168211467870154816186129164422583216562984654833269121 : Rat) / 166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625)
def q11EdgeS000G000082E0LogP5 : Rat := ((6660817403894011289267794145315227034701408482505826881508075685599243715194922020009054775281554562408826971578849 : Rat) / 598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625)
def q11EdgeS000G000082E0LogP6 : Rat := ((614091426278289661482346110067766568514708353430361487882277839391834183648542024031451823684338391776869993440066073301147684664493846081 : Rat) / 2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625)
theorem q11EdgeS000G000082E0LogH6_exact : hsum (q11EdgeS000G000082E0LogY ^ 2) 6 0 = q11EdgeS000G000082E0LogH6 := by
  have hBridge1 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt2 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge6 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge8 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082E0LogH5_exact : hsum (q11EdgeS000G000082E0LogY ^ 2) 5 1 = q11EdgeS000G000082E0LogH5 := by
  have hBridge1 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt2 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge6 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge8 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92194604511945160169569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592494196747303993776225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH6)) = q11EdgeS000G000082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 5 0 q11EdgeS000G000082E0LogH6 q11EdgeS000G000082E0LogH5 q11EdgeS000G000082E0LogH6_exact hBridge32
theorem q11EdgeS000G000082E0LogH4_exact : hsum (q11EdgeS000G000082E0LogY ^ 2) 4 2 = q11EdgeS000G000082E0LogH4 := by
  have hBridge1 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt2 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge6 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge8 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E0LogH4 = N3.frac (1494340281660290754557948) (13172478721406781310512825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39517436164220343931538475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92194604511945160169569 : Int) * (1 : Int) * (39517436164220343931538475 : Int) = (92194604511945160169569 : Int) * 3592494196747303993776225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH5) = N3.frac (92194604511945160169569) (39517436164220343931538475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39517436164220343931538475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13172478721406781310512825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39517436164220343931538475 + (92194604511945160169569 : Int) * 9) * (13172478721406781310512825 : Int) = (1494340281660290754557948 : Int) * 9 * 39517436164220343931538475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH5)) = N3.frac (1494340281660290754557948) (13172478721406781310512825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13172478721406781310512825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13172478721406781310512825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1494340281660290754557948 : Int) * 13172478721406781310512825 = (1494340281660290754557948 : Int) * 13172478721406781310512825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH5)) = q11EdgeS000G000082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 4 1 q11EdgeS000G000082E0LogH5 q11EdgeS000G000082E0LogH4 q11EdgeS000G000082E0LogH5_exact hBridge32
theorem q11EdgeS000G000082E0LogH3_exact : hsum (q11EdgeS000G000082E0LogY ^ 2) 3 3 = q11EdgeS000G000082E0LogH3 := by
  have hBridge1 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt2 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge6 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge8 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E0LogH3 = N3.frac (6898063448906969067697780063009518950086037053787) (47322053363431208769498227142211685822963042585625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E0LogH4 = N3.frac (1494340281660290754557948) (13172478721406781310512825) := rfl
  have hInt19 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13172478721406781310512825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47322053363431208769498227142211685822963042585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92194604511945160169569 : Int) * (1494340281660290754557948 : Int) * (47322053363431208769498227142211685822963042585625 : Int) = (137770111273939243483747614122135261091316684412 : Int) * 3592494196747303993776225 * 13172478721406781310512825 := rfl
  have hBridge23 : ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH4) = N3.frac (137770111273939243483747614122135261091316684412) (47322053363431208769498227142211685822963042585625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47322053363431208769498227142211685822963042585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47322053363431208769498227142211685822963042585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47322053363431208769498227142211685822963042585625 + (137770111273939243483747614122135261091316684412 : Int) * 7) * (47322053363431208769498227142211685822963042585625 : Int) = (6898063448906969067697780063009518950086037053787 : Int) * 7 * 47322053363431208769498227142211685822963042585625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH4)) = N3.frac (6898063448906969067697780063009518950086037053787) (47322053363431208769498227142211685822963042585625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47322053363431208769498227142211685822963042585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47322053363431208769498227142211685822963042585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6898063448906969067697780063009518950086037053787 : Int) * 47322053363431208769498227142211685822963042585625 = (6898063448906969067697780063009518950086037053787 : Int) * 47322053363431208769498227142211685822963042585625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH4)) = q11EdgeS000G000082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 3 2 q11EdgeS000G000082E0LogH4 q11EdgeS000G000082E0LogH3 q11EdgeS000G000082E0LogH4_exact hBridge32
theorem q11EdgeS000G000082E0LogH2_exact : hsum (q11EdgeS000G000082E0LogY ^ 2) 2 4 = q11EdgeS000G000082E0LogH2 := by
  have hBridge1 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt2 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge6 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge8 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E0LogH2 = N3.frac (34636804648828853567621267091428990271530290488349245372681272464423960928) (170004202086292855621870466206977179699269747041583684176096094631651765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E0LogH3 = N3.frac (6898063448906969067697780063009518950086037053787) (47322053363431208769498227142211685822963042585625) := rfl
  have hInt19 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47322053363431208769498227142211685822963042585625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170004202086292855621870466206977179699269747041583684176096094631651765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92194604511945160169569 : Int) * (6898063448906969067697780063009518950086037053787 : Int) * (170004202086292855621870466206977179699269747041583684176096094631651765625 : Int) = (635964231570282443247173850033554331676341080032508537462053538093607803 : Int) * 3592494196747303993776225 * 47322053363431208769498227142211685822963042585625 := rfl
  have hBridge23 : ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH3) = N3.frac (635964231570282443247173850033554331676341080032508537462053538093607803) (170004202086292855621870466206977179699269747041583684176096094631651765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170004202086292855621870466206977179699269747041583684176096094631651765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170004202086292855621870466206977179699269747041583684176096094631651765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170004202086292855621870466206977179699269747041583684176096094631651765625 + (635964231570282443247173850033554331676341080032508537462053538093607803 : Int) * 5) * (170004202086292855621870466206977179699269747041583684176096094631651765625 : Int) = (34636804648828853567621267091428990271530290488349245372681272464423960928 : Int) * 5 * 170004202086292855621870466206977179699269747041583684176096094631651765625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH3)) = N3.frac (34636804648828853567621267091428990271530290488349245372681272464423960928) (170004202086292855621870466206977179699269747041583684176096094631651765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170004202086292855621870466206977179699269747041583684176096094631651765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170004202086292855621870466206977179699269747041583684176096094631651765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34636804648828853567621267091428990271530290488349245372681272464423960928 : Int) * 170004202086292855621870466206977179699269747041583684176096094631651765625 = (34636804648828853567621267091428990271530290488349245372681272464423960928 : Int) * 170004202086292855621870466206977179699269747041583684176096094631651765625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH3)) = q11EdgeS000G000082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 2 3 q11EdgeS000G000082E0LogH3 q11EdgeS000G000082E0LogH2 q11EdgeS000G000082E0LogH3_exact hBridge32
theorem q11EdgeS000G000082E0LogH1_exact : hsum (q11EdgeS000G000082E0LogY ^ 2) 1 5 = q11EdgeS000G000082E0LogH1 := by
  have hBridge1 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt2 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge6 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge8 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E0LogH1 = N3.frac (206773029645377277774035160804731768541471775686845611921511849895181320622103152918477459243021907) (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E0LogH2 = N3.frac (34636804648828853567621267091428990271530290488349245372681272464423960928) (170004202086292855621870466206977179699269747041583684176096094631651765625) := rfl
  have hInt19 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170004202086292855621870466206977179699269747041583684176096094631651765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92194604511945160169569 : Int) * (34636804648828853567621267091428990271530290488349245372681272464423960928 : Int) * (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 : Int) = (3193326506156279722147589521262227823335907298201865751090734719089138015271742187638615110600032 : Int) * 3592494196747303993776225 * 170004202086292855621870466206977179699269747041583684176096094631651765625 := rfl
  have hBridge23 : ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH2) = N3.frac (3193326506156279722147589521262227823335907298201865751090734719089138015271742187638615110600032) (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 + (3193326506156279722147589521262227823335907298201865751090734719089138015271742187638615110600032 : Int) * 3) * (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 : Int) = (206773029645377277774035160804731768541471775686845611921511849895181320622103152918477459243021907 : Int) * 3 * 610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH2)) = N3.frac (206773029645377277774035160804731768541471775686845611921511849895181320622103152918477459243021907) (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206773029645377277774035160804731768541471775686845611921511849895181320622103152918477459243021907 : Int) * 610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 = (206773029645377277774035160804731768541471775686845611921511849895181320622103152918477459243021907 : Int) * 610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH2)) = q11EdgeS000G000082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 1 4 q11EdgeS000G000082E0LogH2 q11EdgeS000G000082E0LogH1 q11EdgeS000G000082E0LogH2_exact hBridge32
theorem q11EdgeS000G000082E0LogH0_exact : hsum (q11EdgeS000G000082E0LogY ^ 2) 0 6 = q11EdgeS000G000082E0LogH0 := by
  have hBridge1 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt2 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge6 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge8 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E0LogH0 = N3.frac (2213140064001463292346879528236588075163742545575187945208214713164996199496622389100529620705882972690424570553208236513708) (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E0LogH1 = N3.frac (206773029645377277774035160804731768541471775686845611921511849895181320622103152918477459243021907) (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625) := rfl
  have hInt19 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92194604511945160169569 : Int) * (206773029645377277774035160804731768541471775686845611921511849895181320622103152918477459243021907 : Int) * (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 : Int) = (19063357691892270335524882726798420585570150122169855299536578304292698367355261120240373151760363844985461349000101748083 : Int) * 3592494196747303993776225 * 610739109417662994155662713850408622154407605165931238511263345528276547820494232192516532397265625 := rfl
  have hBridge23 : ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH1) = N3.frac (19063357691892270335524882726798420585570150122169855299536578304292698367355261120240373151760363844985461349000101748083) (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 + (19063357691892270335524882726798420585570150122169855299536578304292698367355261120240373151760363844985461349000101748083 : Int) * 1) * (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 : Int) = (2213140064001463292346879528236588075163742545575187945208214713164996199496622389100529620705882972690424570553208236513708 : Int) * 1 * 2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH1)) = N3.frac (2213140064001463292346879528236588075163742545575187945208214713164996199496622389100529620705882972690424570553208236513708) (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2213140064001463292346879528236588075163742545575187945208214713164996199496622389100529620705882972690424570553208236513708 : Int) * 2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 = (2213140064001463292346879528236588075163742545575187945208214713164996199496622389100529620705882972690424570553208236513708 : Int) * 2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082E0LogY ^ 2) * q11EdgeS000G000082E0LogH1)) = q11EdgeS000G000082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 0 5 q11EdgeS000G000082E0LogH1 q11EdgeS000G000082E0LogH0 q11EdgeS000G000082E0LogH1_exact hBridge32
theorem q11EdgeS000G000082E0LogP0_exact : (q11EdgeS000G000082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082E0LogP0 := by
  have hBridge1 : q11EdgeS000G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082E0LogP1_exact : (q11EdgeS000G000082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082E0LogP1 := by
  have hBridge1 : q11EdgeS000G000082E0LogP1 = N3.frac (92194604511945160169569) (3592494196747303993776225) := rfl
  have hBridge2 : q11EdgeS000G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt4 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge8 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge10 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92194604511945160169569 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1 * 3592494196747303993776225 := rfl
  have hBridge15 : (q11EdgeS000G000082E0LogP0 * (q11EdgeS000G000082E0LogY ^ 2)) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92194604511945160169569 : Int) * 3592494196747303993776225 = (92194604511945160169569 : Int) * 3592494196747303993776225 := rfl
  have hBridge19 : (q11EdgeS000G000082E0LogP0 * (q11EdgeS000G000082E0LogY ^ 2)) = q11EdgeS000G000082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 0 q11EdgeS000G000082E0LogP0 q11EdgeS000G000082E0LogP1 q11EdgeS000G000082E0LogP0_exact hBridge19
theorem q11EdgeS000G000082E0LogP2_exact : (q11EdgeS000G000082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082E0LogP2 := by
  have hBridge1 : q11EdgeS000G000082E0LogP2 = N3.frac (8499845101113978885187820632397657700833645761) (12906014553663056937135880129694096133535375250625) := rfl
  have hBridge2 : q11EdgeS000G000082E0LogP1 = N3.frac (92194604511945160169569) (3592494196747303993776225) := rfl
  have hBridge3 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt4 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge8 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge10 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge9.trans hBridge8
  have hInt11 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12906014553663056937135880129694096133535375250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92194604511945160169569 : Int) * (92194604511945160169569 : Int) * (12906014553663056937135880129694096133535375250625 : Int) = (8499845101113978885187820632397657700833645761 : Int) * 3592494196747303993776225 * 3592494196747303993776225 := rfl
  have hBridge15 : (q11EdgeS000G000082E0LogP1 * (q11EdgeS000G000082E0LogY ^ 2)) = N3.frac (8499845101113978885187820632397657700833645761) (12906014553663056937135880129694096133535375250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12906014553663056937135880129694096133535375250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12906014553663056937135880129694096133535375250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8499845101113978885187820632397657700833645761 : Int) * 12906014553663056937135880129694096133535375250625 = (8499845101113978885187820632397657700833645761 : Int) * 12906014553663056937135880129694096133535375250625 := rfl
  have hBridge19 : (q11EdgeS000G000082E0LogP1 * (q11EdgeS000G000082E0LogY ^ 2)) = q11EdgeS000G000082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 1 q11EdgeS000G000082E0LogP1 q11EdgeS000G000082E0LogP2 q11EdgeS000G000082E0LogP1_exact hBridge19
theorem q11EdgeS000G000082E0LogP3_exact : (q11EdgeS000G000082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082E0LogP3 := by
  have hBridge1 : q11EdgeS000G000082E0LogP3 = N3.frac (783639857509997803890574921391828371542442052905224975171127238047009) (46364782387170778805964672601902867190709931011341004775298934899541390625) := rfl
  have hBridge2 : q11EdgeS000G000082E0LogP2 = N3.frac (8499845101113978885187820632397657700833645761) (12906014553663056937135880129694096133535375250625) := rfl
  have hBridge3 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt4 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge8 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge10 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge9.trans hBridge8
  have hInt11 : (12906014553663056937135880129694096133535375250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46364782387170778805964672601902867190709931011341004775298934899541390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8499845101113978885187820632397657700833645761 : Int) * (92194604511945160169569 : Int) * (46364782387170778805964672601902867190709931011341004775298934899541390625 : Int) = (783639857509997803890574921391828371542442052905224975171127238047009 : Int) * 12906014553663056937135880129694096133535375250625 * 3592494196747303993776225 := rfl
  have hBridge15 : (q11EdgeS000G000082E0LogP2 * (q11EdgeS000G000082E0LogY ^ 2)) = N3.frac (783639857509997803890574921391828371542442052905224975171127238047009) (46364782387170778805964672601902867190709931011341004775298934899541390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46364782387170778805964672601902867190709931011341004775298934899541390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46364782387170778805964672601902867190709931011341004775298934899541390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (783639857509997803890574921391828371542442052905224975171127238047009 : Int) * 46364782387170778805964672601902867190709931011341004775298934899541390625 = (783639857509997803890574921391828371542442052905224975171127238047009 : Int) * 46364782387170778805964672601902867190709931011341004775298934899541390625 := rfl
  have hBridge19 : (q11EdgeS000G000082E0LogP2 * (q11EdgeS000G000082E0LogY ^ 2)) = q11EdgeS000G000082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 2 q11EdgeS000G000082E0LogP2 q11EdgeS000G000082E0LogP3 q11EdgeS000G000082E0LogP2_exact hBridge19
theorem q11EdgeS000G000082E0LogP4_exact : (q11EdgeS000G000082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082E0LogP4 := by
  have hBridge1 : q11EdgeS000G000082E0LogP4 = N3.frac (72247366742931305938775268520572563782168211467870154816186129164422583216562984654833269121) (166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625) := rfl
  have hBridge2 : q11EdgeS000G000082E0LogP3 = N3.frac (783639857509997803890574921391828371542442052905224975171127238047009) (46364782387170778805964672601902867190709931011341004775298934899541390625) := rfl
  have hBridge3 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt4 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge8 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge10 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge9.trans hBridge8
  have hInt11 : (46364782387170778805964672601902867190709931011341004775298934899541390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (783639857509997803890574921391828371542442052905224975171127238047009 : Int) * (92194604511945160169569 : Int) * (166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625 : Int) = (72247366742931305938775268520572563782168211467870154816186129164422583216562984654833269121 : Int) * 46364782387170778805964672601902867190709931011341004775298934899541390625 * 3592494196747303993776225 := rfl
  have hBridge15 : (q11EdgeS000G000082E0LogP3 * (q11EdgeS000G000082E0LogY ^ 2)) = N3.frac (72247366742931305938775268520572563782168211467870154816186129164422583216562984654833269121) (166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72247366742931305938775268520572563782168211467870154816186129164422583216562984654833269121 : Int) * 166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625 = (72247366742931305938775268520572563782168211467870154816186129164422583216562984654833269121 : Int) * 166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625 := rfl
  have hBridge19 : (q11EdgeS000G000082E0LogP3 * (q11EdgeS000G000082E0LogY ^ 2)) = q11EdgeS000G000082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 3 q11EdgeS000G000082E0LogP3 q11EdgeS000G000082E0LogP4 q11EdgeS000G000082E0LogP3_exact hBridge19
theorem q11EdgeS000G000082E0LogP5_exact : (q11EdgeS000G000082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082E0LogP5 := by
  have hBridge1 : q11EdgeS000G000082E0LogP5 = N3.frac (6660817403894011289267794145315227034701408482505826881508075685599243715194922020009054775281554562408826971578849) (598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625) := rfl
  have hBridge2 : q11EdgeS000G000082E0LogP4 = N3.frac (72247366742931305938775268520572563782168211467870154816186129164422583216562984654833269121) (166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625) := rfl
  have hBridge3 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt4 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge8 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge10 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge9.trans hBridge8
  have hInt11 : (166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72247366742931305938775268520572563782168211467870154816186129164422583216562984654833269121 : Int) * (92194604511945160169569 : Int) * (598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625 : Int) = (6660817403894011289267794145315227034701408482505826881508075685599243715194922020009054775281554562408826971578849 : Int) * 166565211659362634769726194686475078769383892317981246866708185144075422132862063325231781562890625 * 3592494196747303993776225 := rfl
  have hBridge15 : (q11EdgeS000G000082E0LogP4 * (q11EdgeS000G000082E0LogY ^ 2)) = N3.frac (6660817403894011289267794145315227034701408482505826881508075685599243715194922020009054775281554562408826971578849) (598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6660817403894011289267794145315227034701408482505826881508075685599243715194922020009054775281554562408826971578849 : Int) * 598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625 = (6660817403894011289267794145315227034701408482505826881508075685599243715194922020009054775281554562408826971578849 : Int) * 598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625 := rfl
  have hBridge19 : (q11EdgeS000G000082E0LogP4 * (q11EdgeS000G000082E0LogY ^ 2)) = q11EdgeS000G000082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 4 q11EdgeS000G000082E0LogP4 q11EdgeS000G000082E0LogP5 q11EdgeS000G000082E0LogP4_exact hBridge19
theorem q11EdgeS000G000082E0LogP6_exact : (q11EdgeS000G000082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082E0LogP6 := by
  have hBridge1 : q11EdgeS000G000082E0LogP6 = N3.frac (614091426278289661482346110067766568514708353430361487882277839391834183648542024031451823684338391776869993440066073301147684664493846081) (2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625) := rfl
  have hBridge2 : q11EdgeS000G000082E0LogP5 = N3.frac (6660817403894011289267794145315227034701408482505826881508075685599243715194922020009054775281554562408826971578849) (598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625) := rfl
  have hBridge3 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hInt4 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge8 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge10 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge9.trans hBridge8
  have hInt11 : (598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6660817403894011289267794145315227034701408482505826881508075685599243715194922020009054775281554562408826971578849 : Int) * (92194604511945160169569 : Int) * (2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625 : Int) = (614091426278289661482346110067766568514708353430361487882277839391834183648542024031451823684338391776869993440066073301147684664493846081 : Int) * 598384556266246642366733085139033542157683380578095842702366764052919136671618307630987976605669802412392484328420400390625 * 3592494196747303993776225 := rfl
  have hBridge15 : (q11EdgeS000G000082E0LogP5 * (q11EdgeS000G000082E0LogY ^ 2)) = N3.frac (614091426278289661482346110067766568514708353430361487882277839391834183648542024031451823684338391776869993440066073301147684664493846081) (2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (614091426278289661482346110067766568514708353430361487882277839391834183648542024031451823684338391776869993440066073301147684664493846081 : Int) * 2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625 = (614091426278289661482346110067766568514708353430361487882277839391834183648542024031451823684338391776869993440066073301147684664493846081 : Int) * 2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625 := rfl
  have hBridge19 : (q11EdgeS000G000082E0LogP5 * (q11EdgeS000G000082E0LogY ^ 2)) = q11EdgeS000G000082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0LogY ^ 2) 5 q11EdgeS000G000082E0LogP5 q11EdgeS000G000082E0LogP6 q11EdgeS000G000082E0LogP5_exact hBridge19
def q11EdgeS000G000082E0LogPositive : QI := ⟨((482758043209 : Rat) / 274877906944), ((1931032173045 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082E0LogPositive_exact : logPos q11EdgeS000G000082E0LogArgument q11EdgeS000G000082E0LogK = q11EdgeS000G000082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082E0LogArgument q11EdgeS000G000082E0LogK q11EdgeS000G000082E0LogDown q11EdgeS000G000082E0LogUp q11EdgeS000G000082E0LogY q11EdgeS000G000082E0LogH0 q11EdgeS000G000082E0LogP6 q11EdgeS000G000082E0LogPositive
    q11EdgeS000G000082E0LogDown_exact q11EdgeS000G000082E0LogUp_exact q11EdgeS000G000082E0LogY_exact q11EdgeS000G000082E0LogH0_exact q11EdgeS000G000082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E0LogDown = N3.frac (795875983439) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082E0LogUp = N3.frac (49742248965) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G000082E0LogY = N3.frac (-303635644337) (1895387611215) := rfl
  have hBridge7 : q11EdgeS000G000082E0LogH0 = N3.frac (2213140064001463292346879528236588075163742545575187945208214713164996199496622389100529620705882972690424570553208236513708) (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625) := rfl
  have hBridge8 : q11EdgeS000G000082E0LogP6 = N3.frac (614091426278289661482346110067766568514708353430361487882277839391834183648542024031451823684338391776869993440066073301147684664493846081) (2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795875983439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795875983438 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895387611215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895387611214 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303635644337 : Int) * 1 < (0 : Int) * 1895387611215 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303635644336 rfl
  have hBridge16 : q11EdgeS000G000082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082E0LogY) = N3.frac (303635644337) (1895387611215) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303635644337) (1895387611215))
  have hInt18 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303635644337 : Int) * (2213140064001463292346879528236588075163742545575187945208214713164996199496622389100529620705882972690424570553208236513708 : Int) * (4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 : Int) = (-671988209341113725282598166467431005580793554606102780023171326057297257628313134169719637250984993179374038910019899436375219113071596 : Int) * 1895387611215 * 2194076706309571022011354645509789654578172395453018089908678134860703501129267127980289247554122608845439109204208134765625 := rfl
  have hBridge22 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0) = N3.frac (-671988209341113725282598166467431005580793554606102780023171326057297257628313134169719637250984993179374038910019899436375219113071596) (4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-671988209341113725282598166467431005580793554606102780023171326057297257628313134169719637250984993179374038910019899436375219113071596 : Int) * (4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 : Int) = (-1343976418682227450565196332934862011161587109212205560046342652114594515256626268339439274501969986358748077820039798872750438226143192 : Int) * 1 * 4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) = N3.frac (-1343976418682227450565196332934862011161587109212205560046342652114594515256626268339439274501969986358748077820039798872750438226143192) (4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4074501566942747998835085224374210510397223875261727535040441275108292184079642317559768974675854408512474549923033702048204765461399038196985735173148193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303635644337 : Int) * (614091426278289661482346110067766568514708353430361487882277839391834183648542024031451823684338391776869993440066073301147684664493846081 : Int) * (4074501566942747998835085224374210510397223875261727535040441275108292184079642317559768974675854408512474549923033702048204765461399038196985735173148193359375 : Int) = (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297 : Int) * 1895387611215 * 2149693045809701662118756650994421758111524976759885376837079009000824474178999503659457063629119152152258070346909224850694290054900947558837890625 := rfl
  have hBridge32 : ((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) = N3.frac (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297) (4074501566942747998835085224374210510397223875261727535040441275108292184079642317559768974675854408512474549923033702048204765461399038196985735173148193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895387611215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303635644337 : Int) * (-303635644337 : Int) * (3592494196747303993776225 : Int) = (92194604511945160169569 : Int) * 1895387611215 * 1895387611215 := rfl
  have hBridge37 : (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) = N3.frac (92194604511945160169569) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082E0LogY ^ 2) = (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogY) := pow_two q11EdgeS000G000082E0LogY
  have hBridge39 : (q11EdgeS000G000082E0LogY ^ 2) = N3.frac (92194604511945160169569) (3592494196747303993776225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3592494196747303993776225 - (92194604511945160169569 : Int) * 1) * (3592494196747303993776225 : Int) = (3500299592235358833606656 : Int) * 1 * 3592494196747303993776225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2)) = N3.frac (3500299592235358833606656) (3592494196747303993776225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4074501566942747998835085224374210510397223875261727535040441275108292184079642317559768974675854408512474549923033702048204765461399038196985735173148193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3592494196747303993776225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3969937150140710083046894095606252165147079871098947909443090764696610064568107426186120142698828764117670743860415712296060184860211727243254589030400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3500299592235358833606656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297 : Int) * 3592494196747303993776225 * (3969937150140710083046894095606252165147079871098947909443090764696610064568107426186120142698828764117670743860415712296060184860211727243254589030400000000000 : Int) = (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297 : Int) * 4074501566942747998835085224374210510397223875261727535040441275108292184079642317559768974675854408512474549923033702048204765461399038196985735173148193359375 * (3500299592235358833606656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))) = N3.frac (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297) (3969937150140710083046894095606252165147079871098947909443090764696610064568107426186120142698828764117670743860415712296060184860211727243254589030400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3969937150140710083046894095606252165147079871098947909443090764696610064568107426186120142698828764117670743860415712296060184860211727243254589030400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1984968575070355041523447047803126082573539935549473954721545382348305032284053713093060071349414382058835371930207856148030092430105863621627294515200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297 : Int) * (1984968575070355041523447047803126082573539935549473954721545382348305032284053713093060071349414382058835371930207856148030092430105863621627294515200000000000 : Int) = (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297 : Int) * 1 * 3969937150140710083046894095606252165147079871098947909443090764696610064568107426186120142698828764117670743860415712296060184860211727243254589030400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2)))) = N3.frac (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297) (1984968575070355041523447047803126082573539935549473954721545382348305032284053713093060071349414382058835371930207856148030092430105863621627294515200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G000082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G000082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G000082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((49742248965 : Int) * 1099511627776 - (795875983439 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G000082E0LogUp - q11EdgeS000G000082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795875983439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795875983439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795875983439 : Int) = (1 : Int) * 1099511627776 * (795875983439 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082E0LogUp - q11EdgeS000G000082E0LogDown) / q11EdgeS000G000082E0LogDown) = N3.frac (1) (795875983439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1984968575070355041523447047803126082573539935549473954721545382348305032284053713093060071349414382058835371930207856148030092430105863621627294515200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4366930865154781091351583505166877381661787858208842700387399841166271071024918168804732156968711640529437818246457283525666203346232899967580047933440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1343976418682227450565196332934862011161587109212205560046342652114594515256626268339439274501969986358748077820039798872750438226143192 : Int) * 1984968575070355041523447047803126082573539935549473954721545382348305032284053713093060071349414382058835371930207856148030092430105863621627294515200000000000 - (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297 : Int) * 4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375) * (4366930865154781091351583505166877381661787858208842700387399841166271071024918168804732156968711640529437818246457283525666203346232899967580047933440000000000 : Int) = (-1411296033496413694527775804253579748447131356173205539885706113865455446933439708962028437737024634467924964880063036660528188933533252191519003449466840131039 : Int) * 4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 * 1984968575070355041523447047803126082573539935549473954721545382348305032284053713093060071349414382058835371930207856148030092430105863621627294515200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))))) = N3.frac (-1411296033496413694527775804253579748447131356173205539885706113865455446933439708962028437737024634467924964880063036660528188933533252191519003449466840131039) (4366930865154781091351583505166877381661787858208842700387399841166271071024918168804732156968711640529437818246457283525666203346232899967580047933440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4366930865154781091351583505166877381661787858208842700387399841166271071024918168804732156968711640529437818246457283525666203346232899967580047933440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1411296033496413694527775804253579748447131356173205539885706113865455446933439708962028437737024634467924964880063036660528188933533252191519003449466840131039 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4366930865154781091351583505166877381661787858208842700387399841166271071024918168804732156968711640529437818246457283525666203346232899967580047933440000000000) * (213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 : Int) = (374486397321792187495628217116724600423221009176602430583794905091152536843061446942319097660299178964526405481489619484546951486438858359229964226542720146141516438653 : Int) * 4366930865154781091351583505166877381661787858208842700387399841166271071024918168804732156968711640529437818246457283525666203346232899967580047933440000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))))) + ((q11EdgeS000G000082E0LogK : Rat) * L2.lo)) = N3.frac (374486397321792187495628217116724600423221009176602430583794905091152536843061446942319097660299178964526405481489619484546951486438858359229964226542720146141516438653) (213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1984968575070355041523447047803126082573539935549473954721545382348305032284053713093060071349414382058835371930207856148030092430105863621627294515200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1343976418682227450565196332934862011161587109212205560046342652114594515256626268339439274501969986358748077820039798872750438226143192 : Int) * 1984968575070355041523447047803126082573539935549473954721545382348305032284053713093060071349414382058835371930207856148030092430105863621627294515200000000000 + (186460045899835815238517771680871824765470927955464134631965449366995772568387447017412012837967804882716262791255425358647449874699282620775737293297 : Int) * 4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375) * (21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000 : Int) = (-7056480163379947462842491086020507765256476636025667284408319607424037348593291548305618354302058889904333116980557401895021586777422363714210799590267980202661 : Int) * 4158625807194572937701487666158993339288042165098150285194191547531930425779788676626184124526358233004780662342301576179088762646484375 * 1984968575070355041523447047803126082573539935549473954721545382348305032284053713093060071349414382058835371930207856148030092430105863621627294515200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))))) = N3.frac (-7056480163379947462842491086020507765256476636025667284408319607424037348593291548305618354302058889904333116980557401895021586777422363714210799590267980202661) (21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795875983439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7056480163379947462842491086020507765256476636025667284408319607424037348593291548305618354302058889904333116980557401895021586777422363714210799590267980202661 : Int) * 795875983439 + (1 : Int) * 21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000) * (21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000 : Int) = (-7056480163352512718259012365084395839593705063809054461845044464094754083509168508518910057090307598360604323225827089053170598191860601602751845145467980202661 : Int) * 21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000 * 795875983439 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))))) + ((q11EdgeS000G000082E0LogUp - q11EdgeS000G000082E0LogDown) / q11EdgeS000G000082E0LogDown)) = N3.frac (-7056480163352512718259012365084395839593705063809054461845044464094754083509168508518910057090307598360604323225827089053170598191860601602751845145467980202661) (21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7056480163352512718259012365084395839593705063809054461845044464094754083509168508518910057090307598360604323225827089053170598191860601602751845145467980202661 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000) * (213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 : Int) = (374486397362119880410133789569467028343262273528501614161025500043356206683528644539084001934324465551548783250327693399170114706648843892508559589355803290204482265987 : Int) * 21834654325773905456757917525834386908308939291044213501936999205831355355124590844023660784843558202647189091232286417628331016731164499837900239667200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))))) + ((q11EdgeS000G000082E0LogUp - q11EdgeS000G000082E0LogDown) / q11EdgeS000G000082E0LogDown)) + ((q11EdgeS000G000082E0LogK : Rat) * L2.hi)) = N3.frac (374486397362119880410133789569467028343262273528501614161025500043356206683528644539084001934324465551548783250327693399170114706648843892508559589355803290204482265987) (213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1931032172836 : Int) * 213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 ≤ (374486397321792187495628217116724600423221009176602430583794905091152536843061446942319097660299178964526405481489619484546951486438858359229964226542720146141516438653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209169136143769589257262021267393301467562197451887227994018983340726971800839494673574170893622131281017999776000477156860164773545747316422811278887345116422474825728 rfl
  have hInt115 : (374486397321792187495628217116724600423221009176602430583794905091152536843061446942319097660299178964526405481489619484546951486438858359229964226542720146141516438653 : Int) * 1099511627776 < ((1931032172836 : Int)+1) * 213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4059910006366206218889517070833133183892287812216419485834524528719857839049087787594391458365741791708456193064819890291505311719531002306683249112654883577525174271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))))) + ((q11EdgeS000G000082E0LogK : Rat) * L2.lo))) = N3.frac (1931032172836) 1099511627776 := root129_rdn_cert (1931032172836 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1931032173045 : Int)-1) * 213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 < (374486397362119880410133789569467028343262273528501614161025500043356206683528644539084001934324465551548783250327693399170114706648843892508559589355803290204482265987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198294817794207699955273804539215434610822274564586618190875291068753072656029512672875612762018589707060856242337333236527921262927662486146295612786812166691369254911 rfl
  have hInt119 : (374486397362119880410133789569467028343262273528501614161025500043356206683528644539084001934324465551548783250327693399170114706648843892508559589355803290204482265987 : Int) * 1099511627776 ≤ (1931032173045 : Int) * 213229046150135795476151538338226434651454485264103647479853507869446829639888582461168562351987873072726455969065297047151670085265278318729494528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14934228355928095520877733799011000040632210699517029288978216800693756983859069788292949589969283365665599726727963810623748822337615832583198915213187833308630745088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))))) + ((q11EdgeS000G000082E0LogUp - q11EdgeS000G000082E0LogDown) / q11EdgeS000G000082E0LogDown)) + ((q11EdgeS000G000082E0LogK : Rat) * L2.hi))) = N3.frac (1931032173045) 1099511627776 := root129_rup_cert (1931032173045 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082E0LogPositive.lo = N3.frac (482758043209) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G000082E0LogPositive.hi = N3.frac (1931032173045) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1931032172836 : Int) * 274877906944 = (482758043209 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))))) + ((q11EdgeS000G000082E0LogK : Rat) * L2.lo))) = q11EdgeS000G000082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1931032173045 : Int) * 1099511627776 = (1931032173045 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082E0LogY * q11EdgeS000G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082E0LogY) * q11EdgeS000G000082E0LogP6) / ((1 : Rat) - (q11EdgeS000G000082E0LogY ^ 2))))) + ((q11EdgeS000G000082E0LogUp - q11EdgeS000G000082E0LogDown) / q11EdgeS000G000082E0LogDown)) + ((q11EdgeS000G000082E0LogK : Rat) * L2.hi))) = q11EdgeS000G000082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082E0LogValue : QI := ⟨((482758043209 : Rat) / 274877906944), ((1931032173045 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082E0LogValue_exact : logI q11EdgeS000G000082E0LogArgument = q11EdgeS000G000082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082E0LogArgument q11EdgeS000G000082E0LogK q11EdgeS000G000082E0LogPositive q11EdgeS000G000082E0LogValue q11EdgeS000G000082E0LogK_exact q11EdgeS000G000082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E0LogArgument = N3.frac (231630464997131334885672759634115470397201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (231630464997131334885672759634115470397201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231630464997131334885672759634115470397200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082E0LogPositive.lo = N3.frac (482758043209) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G000082E0LogPositive.hi = N3.frac (1931032173045) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G000082E0LogValue.lo = N3.frac (482758043209) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G000082E0LogValue.hi = N3.frac (1931032173045) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (482758043209 : Int) * 274877906944 = (482758043209 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G000082E0LogPositive.lo = q11EdgeS000G000082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1931032173045 : Int) * 1099511627776 = (1931032173045 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G000082E0LogPositive.hi = q11EdgeS000G000082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082E0AtanMagnitude : Rat := ((481279995582064812649 : Rat) / 175640710000000000)
def q11EdgeS000G000082E0AtanReduced : Rat := ((175640710000000000 : Rat) / 481279995582064812649)
def q11EdgeS000G000082E0AtanRatio : Rat := ((175640710000000000 : Rat) / 481279995582064812649)
def q11EdgeS000G000082E0AtanDown : Rat := ((401261229 : Rat) / 1099511627776)
def q11EdgeS000G000082E0AtanUp : Rat := ((200630615 : Rat) / 549755813888)
def q11EdgeS000G000082E0AtanIndex : Nat := 0
theorem q11EdgeS000G000082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082E0AtanArgument = q11EdgeS000G000082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082E0AtanArgument = N3.frac (481279995582064812649) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (481279995582064812649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481279995582064812649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082E0AtanMagnitude = N3.frac (481279995582064812649) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481279995582064812649 : Int) * 175640710000000000 = (481279995582064812649 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082E0AtanArgument = q11EdgeS000G000082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082E0AtanMagnitude = q11EdgeS000G000082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G000082E0AtanMagnitude = N3.frac (481279995582064812649) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (481279995582064812649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481104354872064812648 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (481279995582064812649 : Int) = (175640710000000000 : Int) * 1 * (481279995582064812649 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082E0AtanMagnitude) = N3.frac (175640710000000000) (481279995582064812649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082E0AtanReduced = N3.frac (175640710000000000) (481279995582064812649) := rfl
  have hInt14 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 481279995582064812649 = (175640710000000000 : Int) * 481279995582064812649 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082E0AtanMagnitude) = q11EdgeS000G000082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082E0AtanIndex_exact : atIdx q11EdgeS000G000082E0AtanReduced = q11EdgeS000G000082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G000082E0AtanReduced = N3.frac (175640710000000000) (481279995582064812649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (481279995582064812649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481279995582064812648 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 481279995582064812649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479874869902064812648 rfl
  have hBridge13 : q11EdgeS000G000082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082E0AtanIndex]
theorem q11EdgeS000G000082E0AtanRatio_exact : (q11EdgeS000G000082E0AtanReduced - (q11EdgeS000G000082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082E0AtanReduced * ((q11EdgeS000G000082E0AtanIndex : Rat) / 4)) = q11EdgeS000G000082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G000082E0AtanReduced = N3.frac (175640710000000000) (481279995582064812649) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 481279995582064812649) * (481279995582064812649 : Int) = (175640710000000000 : Int) * 481279995582064812649 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082E0AtanReduced - ((q11EdgeS000G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (481279995582064812649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 481279995582064812649 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082E0AtanReduced * ((q11EdgeS000G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082E0AtanReduced * ((q11EdgeS000G000082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (481279995582064812649 : Int) = (175640710000000000 : Int) * 481279995582064812649 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082E0AtanReduced - ((q11EdgeS000G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082E0AtanReduced * ((q11EdgeS000G000082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (481279995582064812649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082E0AtanRatio = N3.frac (175640710000000000) (481279995582064812649) := rfl
  have hInt35 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (481279995582064812649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 481279995582064812649 = (175640710000000000 : Int) * 481279995582064812649 := rfl
  have hBridge38 : ((q11EdgeS000G000082E0AtanReduced - ((q11EdgeS000G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082E0AtanReduced * ((q11EdgeS000G000082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082E0AtanDown_exact : rdn q11EdgeS000G000082E0AtanRatio = q11EdgeS000G000082E0AtanDown := by
  have hBridge1 : q11EdgeS000G000082E0AtanRatio = N3.frac (175640710000000000) (481279995582064812649) := rfl
  have hInt2 : 0 < (481279995582064812649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (401261229 : Int) * 481279995582064812649 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435458463878807514379 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((401261229 : Int)+1) * 481279995582064812649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45821531703257298269 rfl
  have hBridge5 : (rdn q11EdgeS000G000082E0AtanRatio) = N3.frac (401261229) 1099511627776 := root129_rdn_cert (401261229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (401261229 : Int) * 1099511627776 = (401261229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082E0AtanRatio) = q11EdgeS000G000082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082E0AtanUp_exact : rup q11EdgeS000G000082E0AtanRatio = q11EdgeS000G000082E0AtanUp := by
  have hBridge1 : q11EdgeS000G000082E0AtanRatio = N3.frac (175640710000000000) (481279995582064812649) := rfl
  have hInt2 : 0 < (481279995582064812649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((401261230 : Int)-1) * 481279995582064812649 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435458463878807514378 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (401261230 : Int) * 481279995582064812649 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45821531703257298270 rfl
  have hBridge5 : (rup q11EdgeS000G000082E0AtanRatio) = N3.frac (401261230) 1099511627776 := root129_rup_cert (401261230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082E0AtanUp = N3.frac (200630615) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (401261230 : Int) * 549755813888 = (200630615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082E0AtanRatio) = q11EdgeS000G000082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082E0AtanH0 : Rat := ((994166158927512693951742401414410159493787842839344607932683811413433970020226284759941908702198264969294083444530380929477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G000082E0AtanH1 : Rat := ((822354943114431798511101907250868801204132262956165114265233826582040159120758022474088336615767689 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G000082E0AtanH2 : Rat := ((136047211045489978141712215807080957941470091002823343377203833945440591477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G000082E0AtanH3 : Rat := ((16076516345302593425842034911485932581345324072055 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G000082E0AtanH4 : Rat := ((13298182566665755834453967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G000082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082E0AtanP1 : Rat := ((161010573898590441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G000082E0AtanP2 : Rat := ((25924404907153453402930166656574481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G000082E0AtanP3 : Rat := ((4174103312080211769516171760372520551122371431136121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G000082E0AtanP4 : Rat := ((672074769790042054952860869246925366175378383560671672477741100419361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G000082E0AtanP5 : Rat := ((108211144386657724732664984115363014404370494714537271276160532752152793013511885928201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G000082E0AtanP6 : Rat := ((17423138459918993769604100293032532233736993046993752650955264325391114099207867469003644404136830926641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G000082E0AtanH6_exact : hsum (-q11EdgeS000G000082E0AtanDown ^ 2) 6 0 = q11EdgeS000G000082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge8 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (-161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082E0AtanH5_exact : hsum (-q11EdgeS000G000082E0AtanDown ^ 2) 5 1 = q11EdgeS000G000082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge8 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (-161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-161010573898590441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH6)) = q11EdgeS000G000082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E0AtanDown ^ 2) 5 0 q11EdgeS000G000082E0AtanH6 q11EdgeS000G000082E0AtanH5 q11EdgeS000G000082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9fc4f7161df1b4b3 : q11EdgeS000G000082E0AtanH4 = N3.frac (13298182566665755834453967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanH4_exact : hsum (-q11EdgeS000G000082E0AtanDown ^ 2) 4 2 = q11EdgeS000G000082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge8 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (-161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E0AtanH4 = N3.frac (13298182566665755834453967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fc4f7161df1b4b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-161010573898590441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-161010573898590441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH5) = N3.frac (-161010573898590441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-161010573898590441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298182566665755834453967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH5)) = N3.frac (13298182566665755834453967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298182566665755834453967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298182566665755834453967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH5)) = q11EdgeS000G000082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E0AtanDown ^ 2) 4 1 q11EdgeS000G000082E0AtanH5 q11EdgeS000G000082E0AtanH4 q11EdgeS000G000082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65a4152c3179485a : q11EdgeS000G000082E0AtanH3 = N3.frac (16076516345302593425842034911485932581345324072055) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanH3_exact : hsum (-q11EdgeS000G000082E0AtanDown ^ 2) 3 3 = q11EdgeS000G000082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge8 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (-161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E0AtanH3 = N3.frac (16076516345302593425842034911485932581345324072055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65a4152c3179485a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E0AtanH4 = N3.frac (13298182566665755834453967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fc4f7161df1b4b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-161010573898590441 : Int) * (13298182566665755834453967 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-237905334096342642606913311519267133414383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH4) = N3.frac (-237905334096342642606913311519267133414383) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-237905334096342642606913311519267133414383 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076516345302593425842034911485932581345324072055 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH4)) = N3.frac (16076516345302593425842034911485932581345324072055) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076516345302593425842034911485932581345324072055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076516345302593425842034911485932581345324072055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH4)) = q11EdgeS000G000082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E0AtanDown ^ 2) 3 2 q11EdgeS000G000082E0AtanH4 q11EdgeS000G000082E0AtanH3 q11EdgeS000G000082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_caef96000ed66bc7 : q11EdgeS000G000082E0AtanH2 = N3.frac (136047211045489978141712215807080957941470091002823343377203833945440591477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanH2_exact : hsum (-q11EdgeS000G000082E0AtanDown ^ 2) 2 4 = q11EdgeS000G000082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge8 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (-161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E0AtanH2 = N3.frac (136047211045489978141712215807080957941470091002823343377203833945440591477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_caef96000ed66bc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E0AtanH3 = N3.frac (16076516345302593425842034911485932581345324072055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65a4152c3179485a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-161010573898590441 : Int) * (16076516345302593425842034911485932581345324072055 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2588489123047240338350024753555449233811319863279631968710818226255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH3) = N3.frac (-2588489123047240338350024753555449233811319863279631968710818226255) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2588489123047240338350024753555449233811319863279631968710818226255 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047211045489978141712215807080957941470091002823343377203833945440591477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH3)) = N3.frac (136047211045489978141712215807080957941470091002823343377203833945440591477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047211045489978141712215807080957941470091002823343377203833945440591477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047211045489978141712215807080957941470091002823343377203833945440591477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH3)) = q11EdgeS000G000082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E0AtanDown ^ 2) 2 3 q11EdgeS000G000082E0AtanH3 q11EdgeS000G000082E0AtanH2 q11EdgeS000G000082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d4a630c8ed244616 : q11EdgeS000G000082E0AtanH1 = N3.frac (822354943114431798511101907250868801204132262956165114265233826582040159120758022474088336615767689) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanH1_exact : hsum (-q11EdgeS000G000082E0AtanDown ^ 2) 1 5 = q11EdgeS000G000082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge8 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (-161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E0AtanH1 = N3.frac (822354943114431798511101907250868801204132262956165114265233826582040159120758022474088336615767689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4a630c8ed244616
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E0AtanH2 = N3.frac (136047211045489978141712215807080957941470091002823343377203833945440591477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_caef96000ed66bc7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-161010573898590441 : Int) * (136047211045489978141712215807080957941470091002823343377203833945440591477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-21905039527736993816541469587639302992717048734054792397476504811768262863094917355618271357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH2) = N3.frac (-21905039527736993816541469587639302992717048734054792397476504811768262863094917355618271357) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-21905039527736993816541469587639302992717048734054792397476504811768262863094917355618271357 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354943114431798511101907250868801204132262956165114265233826582040159120758022474088336615767689 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH2)) = N3.frac (822354943114431798511101907250868801204132262956165114265233826582040159120758022474088336615767689) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354943114431798511101907250868801204132262956165114265233826582040159120758022474088336615767689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354943114431798511101907250868801204132262956165114265233826582040159120758022474088336615767689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH2)) = q11EdgeS000G000082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E0AtanDown ^ 2) 1 4 q11EdgeS000G000082E0AtanH2 q11EdgeS000G000082E0AtanH1 q11EdgeS000G000082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e220f6b9ee6066ab : q11EdgeS000G000082E0AtanH0 = N3.frac (994166158927512693951742401414410159493787842839344607932683811413433970020226284759941908702198264969294083444530380929477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanH0_exact : hsum (-q11EdgeS000G000082E0AtanDown ^ 2) 0 6 = q11EdgeS000G000082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge8 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (-161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E0AtanH0 = N3.frac (994166158927512693951742401414410159493787842839344607932683811413433970020226284759941908702198264969294083444530380929477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e220f6b9ee6066ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E0AtanH1 = N3.frac (822354943114431798511101907250868801204132262956165114265233826582040159120758022474088336615767689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4a630c8ed244616
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-161010573898590441 : Int) * (822354943114431798511101907250868801204132262956165114265233826582040159120758022474088336615767689 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-44135947113065786479806749412123148887399906444507120040854715364456257575172471552310654800133528637764977404020283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH1) = N3.frac (-44135947113065786479806749412123148887399906444507120040854715364456257575172471552310654800133528637764977404020283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-44135947113065786479806749412123148887399906444507120040854715364456257575172471552310654800133528637764977404020283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994166158927512693951742401414410159493787842839344607932683811413433970020226284759941908702198264969294083444530380929477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH1)) = N3.frac (994166158927512693951742401414410159493787842839344607932683811413433970020226284759941908702198264969294083444530380929477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994166158927512693951742401414410159493787842839344607932683811413433970020226284759941908702198264969294083444530380929477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994166158927512693951742401414410159493787842839344607932683811413433970020226284759941908702198264969294083444530380929477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082E0AtanDown ^ 2)) * q11EdgeS000G000082E0AtanH1)) = q11EdgeS000G000082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E0AtanDown ^ 2) 0 5 q11EdgeS000G000082E0AtanH1 q11EdgeS000G000082E0AtanH0 q11EdgeS000G000082E0AtanH1_exact hBridge33
theorem q11EdgeS000G000082E0AtanP0_exact : (q11EdgeS000G000082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_866a3f0c4924c034 : q11EdgeS000G000082E0AtanP1 = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanP1_exact : (q11EdgeS000G000082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G000082E0AtanP1 = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_866a3f0c4924c034
  have hBridge2 : q11EdgeS000G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge10 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (161010573898590441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E0AtanP0 * (q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161010573898590441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (161010573898590441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E0AtanP0 * (q11EdgeS000G000082E0AtanDown ^ 2)) = q11EdgeS000G000082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0AtanDown ^ 2) 0 q11EdgeS000G000082E0AtanP0 q11EdgeS000G000082E0AtanP1 q11EdgeS000G000082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aa31a53fded318e1 : q11EdgeS000G000082E0AtanP2 = N3.frac (25924404907153453402930166656574481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanP2_exact : (q11EdgeS000G000082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G000082E0AtanP2 = N3.frac (25924404907153453402930166656574481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa31a53fded318e1
  have hBridge2 : q11EdgeS000G000082E0AtanP1 = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_866a3f0c4924c034
  have hBridge3 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge10 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161010573898590441 : Int) * (161010573898590441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25924404907153453402930166656574481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E0AtanP1 * (q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (25924404907153453402930166656574481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25924404907153453402930166656574481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25924404907153453402930166656574481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E0AtanP1 * (q11EdgeS000G000082E0AtanDown ^ 2)) = q11EdgeS000G000082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0AtanDown ^ 2) 1 q11EdgeS000G000082E0AtanP1 q11EdgeS000G000082E0AtanP2 q11EdgeS000G000082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_846104ed28665a4b : q11EdgeS000G000082E0AtanP3 = N3.frac (4174103312080211769516171760372520551122371431136121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanP3_exact : (q11EdgeS000G000082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G000082E0AtanP3 = N3.frac (4174103312080211769516171760372520551122371431136121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_846104ed28665a4b
  have hBridge2 : q11EdgeS000G000082E0AtanP2 = N3.frac (25924404907153453402930166656574481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa31a53fded318e1
  have hBridge3 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge10 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25924404907153453402930166656574481 : Int) * (161010573898590441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4174103312080211769516171760372520551122371431136121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E0AtanP2 * (q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (4174103312080211769516171760372520551122371431136121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4174103312080211769516171760372520551122371431136121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4174103312080211769516171760372520551122371431136121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E0AtanP2 * (q11EdgeS000G000082E0AtanDown ^ 2)) = q11EdgeS000G000082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0AtanDown ^ 2) 2 q11EdgeS000G000082E0AtanP2 q11EdgeS000G000082E0AtanP3 q11EdgeS000G000082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_082b5a2e34ee65b5 : q11EdgeS000G000082E0AtanP4 = N3.frac (672074769790042054952860869246925366175378383560671672477741100419361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanP4_exact : (q11EdgeS000G000082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G000082E0AtanP4 = N3.frac (672074769790042054952860869246925366175378383560671672477741100419361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_082b5a2e34ee65b5
  have hBridge2 : q11EdgeS000G000082E0AtanP3 = N3.frac (4174103312080211769516171760372520551122371431136121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_846104ed28665a4b
  have hBridge3 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge10 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4174103312080211769516171760372520551122371431136121 : Int) * (161010573898590441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (672074769790042054952860869246925366175378383560671672477741100419361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E0AtanP3 * (q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (672074769790042054952860869246925366175378383560671672477741100419361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (672074769790042054952860869246925366175378383560671672477741100419361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (672074769790042054952860869246925366175378383560671672477741100419361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E0AtanP3 * (q11EdgeS000G000082E0AtanDown ^ 2)) = q11EdgeS000G000082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0AtanDown ^ 2) 3 q11EdgeS000G000082E0AtanP3 q11EdgeS000G000082E0AtanP4 q11EdgeS000G000082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_85d7ca218899560b : q11EdgeS000G000082E0AtanP5 = N3.frac (108211144386657724732664984115363014404370494714537271276160532752152793013511885928201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanP5_exact : (q11EdgeS000G000082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G000082E0AtanP5 = N3.frac (108211144386657724732664984115363014404370494714537271276160532752152793013511885928201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85d7ca218899560b
  have hBridge2 : q11EdgeS000G000082E0AtanP4 = N3.frac (672074769790042054952860869246925366175378383560671672477741100419361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_082b5a2e34ee65b5
  have hBridge3 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge10 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (672074769790042054952860869246925366175378383560671672477741100419361 : Int) * (161010573898590441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (108211144386657724732664984115363014404370494714537271276160532752152793013511885928201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E0AtanP4 * (q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (108211144386657724732664984115363014404370494714537271276160532752152793013511885928201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108211144386657724732664984115363014404370494714537271276160532752152793013511885928201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (108211144386657724732664984115363014404370494714537271276160532752152793013511885928201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E0AtanP4 * (q11EdgeS000G000082E0AtanDown ^ 2)) = q11EdgeS000G000082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0AtanDown ^ 2) 4 q11EdgeS000G000082E0AtanP4 q11EdgeS000G000082E0AtanP5 q11EdgeS000G000082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_52b9503708439505 : q11EdgeS000G000082E0AtanP6 = N3.frac (17423138459918993769604100293032532233736993046993752650955264325391114099207867469003644404136830926641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanP6_exact : (q11EdgeS000G000082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G000082E0AtanP6 = N3.frac (17423138459918993769604100293032532233736993046993752650955264325391114099207867469003644404136830926641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52b9503708439505
  have hBridge2 : q11EdgeS000G000082E0AtanP5 = N3.frac (108211144386657724732664984115363014404370494714537271276160532752152793013511885928201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85d7ca218899560b
  have hBridge3 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (401261229 : Int) * (401261229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (161010573898590441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E0AtanDown ^ 2) = (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanDown) := pow_two q11EdgeS000G000082E0AtanDown
  have hBridge10 : (q11EdgeS000G000082E0AtanDown ^ 2) = N3.frac (161010573898590441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108211144386657724732664984115363014404370494714537271276160532752152793013511885928201 : Int) * (161010573898590441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17423138459918993769604100293032532233736993046993752650955264325391114099207867469003644404136830926641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E0AtanP5 * (q11EdgeS000G000082E0AtanDown ^ 2)) = N3.frac (17423138459918993769604100293032532233736993046993752650955264325391114099207867469003644404136830926641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17423138459918993769604100293032532233736993046993752650955264325391114099207867469003644404136830926641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17423138459918993769604100293032532233736993046993752650955264325391114099207867469003644404136830926641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E0AtanP5 * (q11EdgeS000G000082E0AtanDown ^ 2)) = q11EdgeS000G000082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E0AtanDown ^ 2) 5 q11EdgeS000G000082E0AtanP5 q11EdgeS000G000082E0AtanP6 q11EdgeS000G000082E0AtanP5_exact hBridge19
def q11EdgeS000G000082E0AtanSeries : QI := ⟨((6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Rat) / (5005 * 2 ^ 520)), ((6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G000082E0AtanShifted : QI := ⟨((6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Rat) / (5005 * 2 ^ 520)), ((6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G000082E0AtanPositive : QI := ⟨((514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G000082E0AtanValue : QI := ⟨((863353782483 : Rat) / 549755813888), ((215838445621 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2aded0348e496fb4 : q11EdgeS000G000082E0AtanSeries.lo = N3.frac (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f648af57060a98b6 : q11EdgeS000G000082E0AtanSeries.hi = N3.frac (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanSeries_exact : atser q11EdgeS000G000082E0AtanRatio = q11EdgeS000G000082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082E0AtanRatio q11EdgeS000G000082E0AtanDown q11EdgeS000G000082E0AtanUp q11EdgeS000G000082E0AtanH0 q11EdgeS000G000082E0AtanP6 q11EdgeS000G000082E0AtanSeries
    q11EdgeS000G000082E0AtanDown_exact q11EdgeS000G000082E0AtanUp_exact q11EdgeS000G000082E0AtanH0_exact q11EdgeS000G000082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E0AtanDown = N3.frac (401261229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082E0AtanUp = N3.frac (200630615) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082E0AtanH0 = N3.frac (994166158927512693951742401414410159493787842839344607932683811413433970020226284759941908702198264969294083444530380929477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e220f6b9ee6066ab
  have hBridge7 : q11EdgeS000G000082E0AtanP6 = N3.frac (17423138459918993769604100293032532233736993046993752650955264325391114099207867469003644404136830926641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52b9503708439505
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (401261229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401261229 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (401261229 : Int) * (994166158927512693951742401414410159493787842839344607932683811413433970020226284759941908702198264969294083444530380929477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (398920334761463065488177022682957558908563327682974266933591855436158741920665153880878260254449870803246591185380813979600103347233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanH0) = N3.frac (398920334761463065488177022682957558908563327682974266933591855436158741920665153880878260254449870803246591185380813979600103347233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (401261229 : Int) * (17423138459918993769604100293032532233736993046993752650955264325391114099207867469003644404136830926641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6991229951464262680434684127021494021091421092801167944044317387226294349127376827081521759082917461789176501789 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanP6) = N3.frac (6991229951464262680434684127021494021091421092801167944044317387226294349127376827081521759082917461789176501789) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6991229951464262680434684127021494021091421092801167944044317387226294349127376827081521759082917461789176501789 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6991229951464262680434684127021494021091421092801167944044317387226294349127376827081521759082917461789176501789 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanP6) / (13 : Rat)) = N3.frac (6991229951464262680434684127021494021091421092801167944044317387226294349127376827081521759082917461789176501789) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((398920334761463065488177022682957558908563327682974266933591855436158741920665153880878260254449870803246591185380813979600103347233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6991229951464262680434684127021494021091421092801167944044317387226294349127376827081521759082917461789176501789 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanH0) - ((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanP6) / (13 : Rat))) = N3.frac (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((398920334761463065488177022682957558908563327682974266933591855436158741920665153880878260254449870803246591185380813979600103347233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6991229951464262680434684127021494021091421092801167944044317387226294349127376827081521759082917461789176501789 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6269446204611771768749429010340910770565683114275525945476943461637444865568392576532555484610347474603086355509488562511566400928412792563246764072362131869 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanH0) + ((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanP6) / (13 : Rat))) = N3.frac (6269446204611771768749429010340910770565683114275525945476943461637444865568392576532555484610347474603086355509488562511566400928412792563246764072362131869) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((200630615 : Int) * 1099511627776 - (401261229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G000082E0AtanUp - q11EdgeS000G000082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((6269446204611771768749429010340910770565683114275525945476943461637444865568392576532555484610347474603086355509488562511566400928412792563246764072362131869 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanH0) + ((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G000082E0AtanUp - q11EdgeS000G000082E0AtanDown)) = N3.frac (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082E0AtanSeries.lo = N3.frac (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2aded0348e496fb4
  have hBridge52 : q11EdgeS000G000082E0AtanSeries.hi = N3.frac (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f648af57060a98b6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanH0) - ((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanP6) / (13 : Rat))) = q11EdgeS000G000082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanH0) + ((q11EdgeS000G000082E0AtanDown * q11EdgeS000G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G000082E0AtanUp - q11EdgeS000G000082E0AtanDown)) = q11EdgeS000G000082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4e5e42ea18a735a0 : q11EdgeS000G000082E0AtanShifted.lo = N3.frac (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38452b9f32ff320c : q11EdgeS000G000082E0AtanShifted.hi = N3.frac (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanShifted_exact : atanS q11EdgeS000G000082E0AtanReduced = q11EdgeS000G000082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082E0AtanReduced q11EdgeS000G000082E0AtanRatio q11EdgeS000G000082E0AtanIndex q11EdgeS000G000082E0AtanSeries q11EdgeS000G000082E0AtanShifted
    q11EdgeS000G000082E0AtanIndex_exact q11EdgeS000G000082E0AtanRatio_exact q11EdgeS000G000082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E0AtanSeries.lo = N3.frac (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2aded0348e496fb4
  have hBridge5 : q11EdgeS000G000082E0AtanSeries.hi = N3.frac (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f648af57060a98b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082E0AtanSeries.lo) = N3.frac (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082E0AtanSeries.hi) = N3.frac (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082E0AtanShifted.lo = N3.frac (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e5e42ea18a735a0
  have hBridge17 : q11EdgeS000G000082E0AtanShifted.hi = N3.frac (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38452b9f32ff320c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082E0AtanSeries.lo) = q11EdgeS000G000082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082E0AtanSeries.hi) = q11EdgeS000G000082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_83df4d7f3bb43d75 : q11EdgeS000G000082E0AtanPositive.lo = N3.frac (514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e667159ea91a71a : q11EdgeS000G000082E0AtanPositive.hi = N3.frac (514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E0AtanPositive_exact : atanP q11EdgeS000G000082E0AtanMagnitude = q11EdgeS000G000082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082E0AtanMagnitude q11EdgeS000G000082E0AtanReduced q11EdgeS000G000082E0AtanShifted q11EdgeS000G000082E0AtanPositive
    q11EdgeS000G000082E0AtanReduced_exact q11EdgeS000G000082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E0AtanMagnitude = N3.frac (481279995582064812649) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (481279995582064812649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481104354872064812648 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082E0AtanShifted.lo = N3.frac (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e5e42ea18a735a0
  have hBridge24 : q11EdgeS000G000082E0AtanShifted.hi = N3.frac (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38452b9f32ff320c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (6269446220236123263080970128405804905680480474547259649515124071687525448493378129325482413312479520435863671164422352774206548520129910838084632030344462749 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082E0AtanShifted.hi) = N3.frac (514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (6269446204611771768749429010340910770565677731028463317994679526930667059017996336138314027711030560478698191262839734431409548156658298716801186406455754339 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082E0AtanShifted.lo) = N3.frac (514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082E0AtanPositive.lo = N3.frac (514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83df4d7f3bb43d75
  have hBridge46 : q11EdgeS000G000082E0AtanPositive.hi = N3.frac (514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e667159ea91a71a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082E0AtanShifted.hi) = q11EdgeS000G000082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082E0AtanShifted.lo) = q11EdgeS000G000082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082E0AtanValue_exact : atanI q11EdgeS000G000082E0AtanArgument = q11EdgeS000G000082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082E0AtanArgument q11EdgeS000G000082E0AtanMagnitude q11EdgeS000G000082E0AtanPositive q11EdgeS000G000082E0AtanValue
    q11EdgeS000G000082E0AtanMagnitude_exact q11EdgeS000G000082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E0AtanArgument = N3.frac (481279995582064812649) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (481279995582064812649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481279995582064812649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082E0AtanPositive.lo = N3.frac (514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83df4d7f3bb43d75
  have hBridge10 : q11EdgeS000G000082E0AtanPositive.hi = N3.frac (514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e667159ea91a71a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726707564966 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207214314293805347985100900907441097733654041421325893649843376137403676889626435856131201608221769601731140813574336883141200877983048326071865221584418808901416527748661248 rfl
  have hInt13 : (514577597102355565344631675695144289397305902054561854228532062727791413882843307490228624471947899879966340853234965561904986147059036355629920294812961867729287533083062423 : Int) * 1099511627776 < ((1726707564966 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120452085556598453203219387745001577403231827387584891777434089809019316130481487087684134633601236529072616267594426224881446502260079518566320390112118791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G000082E0AtanPositive.lo) = N3.frac (1726707564966) 1099511627776 := root129_rdn_cert (1726707564966 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726707564968 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207214316095170431320196732584780829105994616546249467569912680936573973926758845755188107534863549191990920847462240541842872088106248415623891731561373887319828135344603135 rfl
  have hInt17 : (514577597102653576200882959757347680437990141184429879606999703675854309988123680220984359439520390959528350530810611633100516410895885107619490384543612640093233160848576361 : Int) * 1099511627776 ≤ (1726707564968 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120452083755233369868123556067661846030891252262661317857364785009849019093349077188627228706959456938812836233706522566179775292136879429014293880135163712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G000082E0AtanPositive.hi) = N3.frac (1726707564968) 1099511627776 := root129_rup_cert (1726707564968 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082E0AtanValue.lo = N3.frac (863353782483) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G000082E0AtanValue.hi = N3.frac (215838445621) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726707564966 : Int) * 549755813888 = (863353782483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082E0AtanPositive.lo) = q11EdgeS000G000082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726707564968 : Int) * 137438953472 = (215838445621 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082E0AtanPositive.hi) = q11EdgeS000G000082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082E0 : EV := ⟨⟨((-80232604963 : Rat) / 274877906944), ((-20058151225 : Rat) / 68719476736)⟩, ⟨((482758043209 : Rat) / 549755813888), ((1931032173045 : Rat) / 2199023255552)⟩, ⟨((863353782483 : Rat) / 549755813888), ((215838445621 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G000082E0AtU_exact : edge q11EdgeS000G000082E0U q11EdgeS000G000082Y = q11EdgeS000G000082E0 := by
  refine q11Edge082_exact q11EdgeS000G000082E0U q11EdgeS000G000082Y q11EdgeS000G000082E0LogArgument q11EdgeS000G000082E0AtanArgument q11EdgeS000G000082E0LogValue q11EdgeS000G000082E0AtanValue q11EdgeS000G000082E0
    q11EdgeS000G000082E0LogArgument_exact q11EdgeS000G000082E0AtanArgument_exact q11EdgeS000G000082E0LogValue_exact q11EdgeS000G000082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E0U = N3.frac (481279995582064812649) (200000029413683005000) := rfl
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
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (481279995582064812649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481279995582064812649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082E0LogValue.lo = N3.frac (482758043209) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G000082E0LogValue.hi = N3.frac (1931032173045) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (482758043209 : Int) * (549755813888 : Int) = (482758043209 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.lo) = N3.frac (482758043209) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1931032173045 : Int) * (2199023255552 : Int) = (1931032173045 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.hi) = N3.frac (1931032173045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082E0AtanValue.lo = N3.frac (863353782483) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G000082E0AtanValue.hi = N3.frac (215838445621) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((482758043209 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-66997770679 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.lo) - (1 : Rat)) = N3.frac (-66997770679) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109951178947943239857408573440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481279995582064812649 : Int) * (-66997770679 : Int) * (109951178947943239857408573440000 : Int) = (-32244686776397311443172800518671 : Int) * 200000029413683005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.lo) - (1 : Rat))) = N3.frac (-32244686776397311443172800518671) (109951178947943239857408573440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (863353782483 : Int) * (171798717106161312277200896 : Int) = (236937611463280754578125 : Int) * 40000005882736601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082E0AtanValue.lo) = N3.frac (236937611463280754578125) (171798717106161312277200896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109951178947943239857408573440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8457782995995633835185274880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32244686776397311443172800518671 : Int) * 171798717106161312277200896 + (236937611463280754578125 : Int) * 109951178947943239857408573440000) * (8457782995995633835185274880000 : Int) = (-2468695900389293212326369270667 : Int) * 109951178947943239857408573440000 * 171798717106161312277200896 := rfl
  have hBridge57 : ((q11EdgeS000G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E0AtanValue.lo)) = N3.frac (-2468695900389293212326369270667) (8457782995995633835185274880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1931032173045 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-267991082507 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.hi) - (1 : Rat)) = N3.frac (-267991082507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481279995582064812649 : Int) * (-267991082507 : Int) * (439804715791772959429634293760000 : Int) = (-128978747005001726696039656231043 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.hi) - (1 : Rat))) = N3.frac (-128978747005001726696039656231043) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42949679276540328069300224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (215838445621 : Int) * (42949679276540328069300224 : Int) = (59234402865888798296875 : Int) * 40000005882736601 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082E0AtanValue.hi) = N3.frac (59234402865888798296875) (42949679276540328069300224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42949679276540328069300224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-128978747005001726696039656231043 : Int) * 42949679276540328069300224 + (59234402865888798296875 : Int) * 439804715791772959429634293760000) * (439804715791772959429634293760000 : Int) = (-128372186719655025401479656231043 : Int) * 439804715791772959429634293760000 * 42949679276540328069300224 := rfl
  have hBridge77 : ((q11EdgeS000G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E0AtanValue.hi)) = N3.frac (-128372186719655025401479656231043) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8457782995995633835185274880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-320930419852 : Int) * 8457782995995633835185274880000 ≤ (-2468695900389293212326369270667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1015469517752972887289818513408 rfl
  have hInt80 : (-2468695900389293212326369270667 : Int) * 1099511627776 < ((-320930419852 : Int)+1) * 8457782995995633835185274880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7442313478242660947895456366591 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E0AtanValue.lo))) = N3.frac (-320930419852) 1099511627776 := root129_rdn_cert (-320930419852 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439804715791772959429634293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-320930419600 : Int)-1) * 439804715791772959429634293760000 < (-128372186719655025401479656231043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259740061118558788833105917509631 rfl
  have hInt84 : (-128372186719655025401479656231043 : Int) * 1099511627776 ≤ (-320930419600 : Int) * 439804715791772959429634293760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180064654673214170596528376250368 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E0AtanValue.hi))) = N3.frac (-320930419600) 1099511627776 := root129_rup_cert (-320930419600 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082E0.g.lo = N3.frac (-80232604963) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-320930419852 : Int) * 274877906944 = (-80232604963 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E0AtanValue.lo))) = q11EdgeS000G000082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082E0.g.hi = N3.frac (-20058151225) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-320930419600 : Int) * 68719476736 = (-20058151225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E0AtanValue.hi))) = q11EdgeS000G000082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082E0.l.lo = N3.frac (482758043209) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (482758043209 : Int) * 549755813888 = (482758043209 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.lo) = q11EdgeS000G000082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082E0.l.hi = N3.frac (1931032173045) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1931032173045 : Int) * 2199023255552 = (1931032173045 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E0LogValue.hi) = q11EdgeS000G000082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082E0.a.lo = N3.frac (863353782483) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (863353782483 : Int) * 549755813888 = (863353782483 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G000082E0AtanValue.lo = q11EdgeS000G000082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082E0.a.hi = N3.frac (215838445621) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (215838445621 : Int) * 137438953472 = (215838445621 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G000082E0AtanValue.hi = q11EdgeS000G000082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082E0_exact : edge (q11EdgeS000G000082X) q11EdgeS000G000082Y = q11EdgeS000G000082E0 := by
  rw [q11EdgeS000G000082E0U_exact]
  exact q11EdgeS000G000082E0AtU_exact

end Li2Lean.P0.Q11Data
end
