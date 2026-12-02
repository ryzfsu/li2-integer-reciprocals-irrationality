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
def q11EdgeS000G000082F04U : Rat := ((1381280127943638335149 : Rat) / 200000029413683005000)
def q11EdgeS000G000082F04LogArgument : Rat := ((1907934822701652898027911875408776448852201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082F04AtanArgument : Rat := ((1381280127943638335149 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082F04U_exact : q11EdgeS000G000082X + frequencyEdge 4 = q11EdgeS000G000082F04U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 2 + (9 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (1381280127943638335149 : Int) * 200000029413683005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G000082X + frequencyEdge 4) = N3.frac (1381280127943638335149) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082F04U = N3.frac (1381280127943638335149) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1381280127943638335149 : Int) * 200000029413683005000 = (1381280127943638335149 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X + frequencyEdge 4) = q11EdgeS000G000082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082F04LogArgument_exact : q11EdgeS000G000082F04U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082F04LogArgument := by
  have hBridge1 : q11EdgeS000G000082F04U = N3.frac (1381280127943638335149) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1381280127943638335149 : Int) * (1381280127943638335149 : Int) * (40000011765474067164747918625830025000000 : Int) = (1907934791851993888723811875408776448852201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082F04U * q11EdgeS000G000082F04U) = N3.frac (1907934791851993888723811875408776448852201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04U ^ 2) = (q11EdgeS000G000082F04U * q11EdgeS000G000082F04U) := pow_two q11EdgeS000G000082F04U
  have hBridge8 : (q11EdgeS000G000082F04U ^ 2) = N3.frac (1907934791851993888723811875408776448852201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1907934791851993888723811875408776448852201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (1907934822701652898027911875408776448852201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082F04U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (1907934822701652898027911875408776448852201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082F04LogArgument = N3.frac (1907934822701652898027911875408776448852201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1907934822701652898027911875408776448852201 : Int) * 40000011765474067164747918625830025000000 = (1907934822701652898027911875408776448852201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082F04U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082F04AtanArgument_exact : q11EdgeS000G000082F04U / q11EdgeS000G000082Y = q11EdgeS000G000082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G000082F04U = N3.frac (1381280127943638335149) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1381280127943638335149 : Int) * 40000005882736601 * (175640710000000000 : Int) = (1381280127943638335149 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082F04U / q11EdgeS000G000082Y) = N3.frac (1381280127943638335149) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082F04AtanArgument = N3.frac (1381280127943638335149) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1381280127943638335149 : Int) * 175640710000000000 = (1381280127943638335149 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082F04U / q11EdgeS000G000082Y) = q11EdgeS000G000082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082F04LogK : Int := 6
def q11EdgeS000G000082F04LogDown : Rat := ((819451525609 : Rat) / 1099511627776)
def q11EdgeS000G000082F04LogUp : Rat := ((409725762805 : Rat) / 549755813888)
def q11EdgeS000G000082F04LogY : Rat := ((-280060102167 : Rat) / 1918963153385)
theorem q11EdgeS000G000082F04LogK_exact : logRed q11EdgeS000G000082F04LogArgument = q11EdgeS000G000082F04LogK := by
  have hBridge1 : q11EdgeS000G000082F04LogArgument = N3.frac (1907934822701652898027911875408776448852201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15465905205716443737564661590666022987801 : Int) * 1907934822701652898027911875408776448852201 + (-737698260680485456108192470669237330467083 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082F04LogArgument.num = (1907934822701652898027911875408776448852201 : Int) ∧ q11EdgeS000G000082F04LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (15465905205716443737564661590666022987801) (-737698260680485456108192470669237330467083) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1907934822701652898027911875408776448852201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1907934822701652898027911875408776448852201 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1907934822701652898027911875408776448852201 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1907934822701652898027911875408776448852201 : Int) * 1 * (2560000752990340298543866792053121600000000 : Int) = (1907934822701652898027911875408776448852201 : Int) * 40000011765474067164747918625830025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082F04LogArgument / pow2z (6 : Int)) = N3.frac (1907934822701652898027911875408776448852201) (2560000752990340298543866792053121600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1907934822701652898027911875408776448852201 : Int) * 3 ≤ (4 : Int) * 2560000752990340298543866792053121600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4516198543856402500091731541986157053443397 rfl
  have hBridge42 : (q11EdgeS000G000082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2560000752990340298543866792053121600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2560000752990340298543866792053121599999999 rfl
  have hInt45 : (2 : Int) * 2560000752990340298543866792053121600000000 ≤ (1907934822701652898027911875408776448852201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 603802962124278096996002042120086146556603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G000082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1907934822701652898027911875408776448852201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS000G000082F04LogDown_exact : rdn (q11EdgeS000G000082F04LogArgument / pow2z q11EdgeS000G000082F04LogK) = q11EdgeS000G000082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F04LogArgument = N3.frac (1907934822701652898027911875408776448852201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2560000752990340298543866792053121600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1907934822701652898027911875408776448852201 : Int) * 1 * (2560000752990340298543866792053121600000000 : Int) = (1907934822701652898027911875408776448852201 : Int) * 40000011765474067164747918625830025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F04LogArgument / pow2z q11EdgeS000G000082F04LogK) = N3.frac (1907934822701652898027911875408776448852201) (2560000752990340298543866792053121600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2560000752990340298543866792053121600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819451525609 : Int) * 2560000752990340298543866792053121600000000 ≤ (1907934822701652898027911875408776448852201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1085209434572962454981446183185273950334976 rfl
  have hInt18 : (1907934822701652898027911875408776448852201 : Int) * 1099511627776 < ((819451525609 : Int)+1) * 2560000752990340298543866792053121600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1474791318417377843562420608867847649665023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082F04LogArgument / pow2z q11EdgeS000G000082F04LogK)) = N3.frac (819451525609) 1099511627776 := root129_rdn_cert (819451525609 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F04LogDown = N3.frac (819451525609) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819451525609 : Int) * 1099511627776 = (819451525609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082F04LogArgument / pow2z q11EdgeS000G000082F04LogK)) = q11EdgeS000G000082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F04LogUp_exact : rup (q11EdgeS000G000082F04LogArgument / pow2z q11EdgeS000G000082F04LogK) = q11EdgeS000G000082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F04LogArgument = N3.frac (1907934822701652898027911875408776448852201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2560000752990340298543866792053121600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1907934822701652898027911875408776448852201 : Int) * 1 * (2560000752990340298543866792053121600000000 : Int) = (1907934822701652898027911875408776448852201 : Int) * 40000011765474067164747918625830025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F04LogArgument / pow2z q11EdgeS000G000082F04LogK) = N3.frac (1907934822701652898027911875408776448852201) (2560000752990340298543866792053121600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2560000752990340298543866792053121600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819451525610 : Int)-1) * 2560000752990340298543866792053121600000000 < (1907934822701652898027911875408776448852201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085209434572962454981446183185273950334975 rfl
  have hInt18 : (1907934822701652898027911875408776448852201 : Int) * 1099511627776 ≤ (819451525610 : Int) * 2560000752990340298543866792053121600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1474791318417377843562420608867847649665024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082F04LogArgument / pow2z q11EdgeS000G000082F04LogK)) = N3.frac (819451525610) 1099511627776 := root129_rup_cert (819451525610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F04LogUp = N3.frac (409725762805) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819451525610 : Int) * 549755813888 = (409725762805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082F04LogArgument / pow2z q11EdgeS000G000082F04LogK)) = q11EdgeS000G000082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F04LogY_exact : logCoordinate q11EdgeS000G000082F04LogDown = q11EdgeS000G000082F04LogY := by
  have hBridge1 : q11EdgeS000G000082F04LogDown = N3.frac (819451525609) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819451525609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280060102167 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082F04LogDown - (1 : Rat)) = N3.frac (-280060102167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819451525609 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918963153385 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082F04LogDown + (1 : Rat)) = N3.frac (1918963153385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280060102167 : Int) * 1099511627776 * (1918963153385 : Int) = (-280060102167 : Int) * 1099511627776 * (1918963153385 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082F04LogDown - (1 : Rat)) / (q11EdgeS000G000082F04LogDown + (1 : Rat))) = N3.frac (-280060102167) (1918963153385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082F04LogDown = ((q11EdgeS000G000082F04LogDown - (1 : Rat)) / (q11EdgeS000G000082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082F04LogDown = N3.frac (-280060102167) (1918963153385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt23 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280060102167 : Int) * 1918963153385 = (-280060102167 : Int) * 1918963153385 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082F04LogDown = q11EdgeS000G000082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082F04LogH0 : Rat := ((52513303130380589255397983288094931260866352015006238090370337038204367390880831169601794576669808274360232387154060959967068 : Rat) / 52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125)
def q11EdgeS000G000082F04LogH1 : Rat := ((14342457377427068379232355492733806263995720890736030408575148479261429427332140345441544542126908461 : Rat) / 42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375)
def q11EdgeS000G000082F04LogH2 : Rat := ((780886264244859638225296074109617567904350104215895141437351777753724087008 : Rat) / 3844948613019759830377190019666947268364320608618514313897728034434488328125)
def q11EdgeS000G000082F04LogH3 : Rat := ((151676480680038119516385189045660815714104305031447 : Rat) / 1044136477460217833514416274389178015720050426598125)
def q11EdgeS000G000082F04LogH4 : Rat := ((41212518371974447709403476 : Rat) / 364559538820881000658864275)
def q11EdgeS000G000082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F04LogP1 : Rat := ((78433660825790478095889 : Rat) / 3682419584049303036958225)
def q11EdgeS000G000082F04LogP2 : Rat := ((6151839150535139862350724161316930299078700321 : Rat) / 13560213992989841993693717849210104100260395150625)
def q11EdgeS000G000082F04LogP3 : Rat := ((482511265387892171305484306655639998402642664492606887145700933080369 : Rat) / 49934397571685192602301169086583730757978189722318367712957506940707640625)
def q11EdgeS000G000082F04LogP4 : Rat := ((37845124934056911212155966525157566746084538206047387281418748704580425795538045698525503041 : Rat) / 183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625)
def q11EdgeS000G000082F04LogP5 : Rat := ((2968331692987486007557935319297208203173990543607020069215557171334088489447773595057017280526326775403755559098449 : Rat) / 677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625)
def q11EdgeS000G000082F04LogP6 : Rat := ((232817121226224909670872205044204732951206741137148951288901204236021231960575654909109098257496834947432335702692549703096165575013176161 : Rat) / 2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625)
theorem q11EdgeS000G000082F04LogH6_exact : hsum (q11EdgeS000G000082F04LogY ^ 2) 6 0 = q11EdgeS000G000082F04LogH6 := by
  have hBridge1 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt2 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge6 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge8 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082F04LogH5_exact : hsum (q11EdgeS000G000082F04LogY ^ 2) 5 1 = q11EdgeS000G000082F04LogH5 := by
  have hBridge1 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt2 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge6 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge8 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78433660825790478095889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3682419584049303036958225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH6)) = q11EdgeS000G000082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 5 0 q11EdgeS000G000082F04LogH6 q11EdgeS000G000082F04LogH5 q11EdgeS000G000082F04LogH6_exact hBridge32
theorem q11EdgeS000G000082F04LogH4_exact : hsum (q11EdgeS000G000082F04LogY ^ 2) 4 2 = q11EdgeS000G000082F04LogH4 := by
  have hBridge1 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt2 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge6 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge8 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F04LogH4 = N3.frac (41212518371974447709403476) (364559538820881000658864275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40506615424542333406540475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78433660825790478095889 : Int) * (1 : Int) * (40506615424542333406540475 : Int) = (78433660825790478095889 : Int) * 3682419584049303036958225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH5) = N3.frac (78433660825790478095889) (40506615424542333406540475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40506615424542333406540475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364559538820881000658864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40506615424542333406540475 + (78433660825790478095889 : Int) * 9) * (364559538820881000658864275 : Int) = (41212518371974447709403476 : Int) * 9 * 40506615424542333406540475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH5)) = N3.frac (41212518371974447709403476) (364559538820881000658864275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364559538820881000658864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364559538820881000658864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41212518371974447709403476 : Int) * 364559538820881000658864275 = (41212518371974447709403476 : Int) * 364559538820881000658864275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH5)) = q11EdgeS000G000082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 4 1 q11EdgeS000G000082F04LogH5 q11EdgeS000G000082F04LogH4 q11EdgeS000G000082F04LogH5_exact hBridge32
theorem q11EdgeS000G000082F04LogH3_exact : hsum (q11EdgeS000G000082F04LogY ^ 2) 3 3 = q11EdgeS000G000082F04LogH3 := by
  have hBridge1 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt2 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge6 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge8 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F04LogH3 = N3.frac (151676480680038119516385189045660815714104305031447) (1044136477460217833514416274389178015720050426598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F04LogH4 = N3.frac (41212518371974447709403476) (364559538820881000658864275) := rfl
  have hInt19 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364559538820881000658864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149162353922888261930630896341311145102864346656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78433660825790478095889 : Int) * (41212518371974447709403476 : Int) * (149162353922888261930630896341311145102864346656875 : Int) = (359160965307122512250613243478524373034279767796 : Int) * 3682419584049303036958225 * 364559538820881000658864275 := rfl
  have hBridge23 : ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH4) = N3.frac (359160965307122512250613243478524373034279767796) (149162353922888261930630896341311145102864346656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149162353922888261930630896341311145102864346656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1044136477460217833514416274389178015720050426598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149162353922888261930630896341311145102864346656875 + (359160965307122512250613243478524373034279767796 : Int) * 7) * (1044136477460217833514416274389178015720050426598125 : Int) = (151676480680038119516385189045660815714104305031447 : Int) * 7 * 149162353922888261930630896341311145102864346656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH4)) = N3.frac (151676480680038119516385189045660815714104305031447) (1044136477460217833514416274389178015720050426598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1044136477460217833514416274389178015720050426598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1044136477460217833514416274389178015720050426598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151676480680038119516385189045660815714104305031447 : Int) * 1044136477460217833514416274389178015720050426598125 = (151676480680038119516385189045660815714104305031447 : Int) * 1044136477460217833514416274389178015720050426598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH4)) = q11EdgeS000G000082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 3 2 q11EdgeS000G000082F04LogH4 q11EdgeS000G000082F04LogH3 q11EdgeS000G000082F04LogH4_exact hBridge32
theorem q11EdgeS000G000082F04LogH2_exact : hsum (q11EdgeS000G000082F04LogY ^ 2) 2 4 = q11EdgeS000G000082F04LogH2 := by
  have hBridge1 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt2 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge6 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge8 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F04LogH2 = N3.frac (780886264244859638225296074109617567904350104215895141437351777753724087008) (3844948613019759830377190019666947268364320608618514313897728034434488328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F04LogH3 = N3.frac (151676480680038119516385189045660815714104305031447) (1044136477460217833514416274389178015720050426598125) := rfl
  have hInt19 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1044136477460217833514416274389178015720050426598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3844948613019759830377190019666947268364320608618514313897728034434488328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78433660825790478095889 : Int) * (151676480680038119516385189045660815714104305031447 : Int) * (3844948613019759830377190019666947268364320608618514313897728034434488328125 : Int) = (11896541640907672149858070176228114231485982492192278657806170866826421383 : Int) * 3682419584049303036958225 * 1044136477460217833514416274389178015720050426598125 := rfl
  have hBridge23 : ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH3) = N3.frac (11896541640907672149858070176228114231485982492192278657806170866826421383) (3844948613019759830377190019666947268364320608618514313897728034434488328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3844948613019759830377190019666947268364320608618514313897728034434488328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3844948613019759830377190019666947268364320608618514313897728034434488328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3844948613019759830377190019666947268364320608618514313897728034434488328125 + (11896541640907672149858070176228114231485982492192278657806170866826421383 : Int) * 5) * (3844948613019759830377190019666947268364320608618514313897728034434488328125 : Int) = (780886264244859638225296074109617567904350104215895141437351777753724087008 : Int) * 5 * 3844948613019759830377190019666947268364320608618514313897728034434488328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH3)) = N3.frac (780886264244859638225296074109617567904350104215895141437351777753724087008) (3844948613019759830377190019666947268364320608618514313897728034434488328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3844948613019759830377190019666947268364320608618514313897728034434488328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3844948613019759830377190019666947268364320608618514313897728034434488328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (780886264244859638225296074109617567904350104215895141437351777753724087008 : Int) * 3844948613019759830377190019666947268364320608618514313897728034434488328125 = (780886264244859638225296074109617567904350104215895141437351777753724087008 : Int) * 3844948613019759830377190019666947268364320608618514313897728034434488328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH3)) = q11EdgeS000G000082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 2 3 q11EdgeS000G000082F04LogH3 q11EdgeS000G000082F04LogH2 q11EdgeS000G000082F04LogH3_exact hBridge32
theorem q11EdgeS000G000082F04LogH1_exact : hsum (q11EdgeS000G000082F04LogY ^ 2) 1 5 = q11EdgeS000G000082F04LogH1 := by
  have hBridge1 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt2 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge6 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge8 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F04LogH1 = N3.frac (14342457377427068379232355492733806263995720890736030408575148479261429427332140345441544542126908461) (42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F04LogH2 = N3.frac (780886264244859638225296074109617567904350104215895141437351777753724087008) (3844948613019759830377190019666947268364320608618514313897728034434488328125) := rfl
  have hInt19 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3844948613019759830377190019666947268364320608618514313897728034434488328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14158714072247168621927671807650211635101740971809244600791978723785477048541501263479114265717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78433660825790478095889 : Int) * (780886264244859638225296074109617567904350104215895141437351777753724087008 : Int) * (14158714072247168621927671807650211635101740971809244600791978723785477048541501263479114265717578125 : Int) = (61247768393299919101561228361198209631326639642261935927723251825317459596879693987476758803110112 : Int) * 3682419584049303036958225 * 3844948613019759830377190019666947268364320608618514313897728034434488328125 := rfl
  have hBridge23 : ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH2) = N3.frac (61247768393299919101561228361198209631326639642261935927723251825317459596879693987476758803110112) (14158714072247168621927671807650211635101740971809244600791978723785477048541501263479114265717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14158714072247168621927671807650211635101740971809244600791978723785477048541501263479114265717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14158714072247168621927671807650211635101740971809244600791978723785477048541501263479114265717578125 + (61247768393299919101561228361198209631326639642261935927723251825317459596879693987476758803110112 : Int) * 3) * (42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375 : Int) = (14342457377427068379232355492733806263995720890736030408575148479261429427332140345441544542126908461 : Int) * 3 * 14158714072247168621927671807650211635101740971809244600791978723785477048541501263479114265717578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH2)) = N3.frac (14342457377427068379232355492733806263995720890736030408575148479261429427332140345441544542126908461) (42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14342457377427068379232355492733806263995720890736030408575148479261429427332140345441544542126908461 : Int) * 42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375 = (14342457377427068379232355492733806263995720890736030408575148479261429427332140345441544542126908461 : Int) * 42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH2)) = q11EdgeS000G000082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 1 4 q11EdgeS000G000082F04LogH2 q11EdgeS000G000082F04LogH1 q11EdgeS000G000082F04LogH2_exact hBridge32
theorem q11EdgeS000G000082F04LogH0_exact : hsum (q11EdgeS000G000082F04LogY ^ 2) 0 6 = q11EdgeS000G000082F04LogH0 := by
  have hBridge1 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt2 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge6 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge8 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F04LogH0 = N3.frac (52513303130380589255397983288094931260866352015006238090370337038204367390880831169601794576669808274360232387154060959967068) (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F04LogH1 = N3.frac (14342457377427068379232355492733806263995720890736030408575148479261429427332140345441544542126908461) (42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375) := rfl
  have hInt19 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78433660825790478095889 : Int) * (14342457377427068379232355492733806263995720890736030408575148479261429427332140345441544542126908461 : Int) * (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 : Int) = (374977145783157030276290244735097368747632450382019817326540761227834129425165036404806100491582469722170799757147161138943 : Int) * 3682419584049303036958225 * 42476142216741505865783015422950634905305222915427733802375936171356431145624503790437342797152734375 := rfl
  have hBridge23 : ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH1) = N3.frac (374977145783157030276290244735097368747632450382019817326540761227834129425165036404806100491582469722170799757147161138943) (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 + (374977145783157030276290244735097368747632450382019817326540761227834129425165036404806100491582469722170799757147161138943 : Int) * 1) * (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 : Int) = (52513303130380589255397983288094931260866352015006238090370337038204367390880831169601794576669808274360232387154060959967068 : Int) * 1 * 52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH1)) = N3.frac (52513303130380589255397983288094931260866352015006238090370337038204367390880831169601794576669808274360232387154060959967068) (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52513303130380589255397983288094931260866352015006238090370337038204367390880831169601794576669808274360232387154060959967068 : Int) * 52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 = (52513303130380589255397983288094931260866352015006238090370337038204367390880831169601794576669808274360232387154060959967068 : Int) * 52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F04LogY ^ 2) * q11EdgeS000G000082F04LogH1)) = q11EdgeS000G000082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 0 5 q11EdgeS000G000082F04LogH1 q11EdgeS000G000082F04LogH0 q11EdgeS000G000082F04LogH1_exact hBridge32
theorem q11EdgeS000G000082F04LogP0_exact : (q11EdgeS000G000082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F04LogP0 := by
  have hBridge1 : q11EdgeS000G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082F04LogP1_exact : (q11EdgeS000G000082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F04LogP1 := by
  have hBridge1 : q11EdgeS000G000082F04LogP1 = N3.frac (78433660825790478095889) (3682419584049303036958225) := rfl
  have hBridge2 : q11EdgeS000G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt4 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge8 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge10 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78433660825790478095889 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1 * 3682419584049303036958225 := rfl
  have hBridge15 : (q11EdgeS000G000082F04LogP0 * (q11EdgeS000G000082F04LogY ^ 2)) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78433660825790478095889 : Int) * 3682419584049303036958225 = (78433660825790478095889 : Int) * 3682419584049303036958225 := rfl
  have hBridge19 : (q11EdgeS000G000082F04LogP0 * (q11EdgeS000G000082F04LogY ^ 2)) = q11EdgeS000G000082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 0 q11EdgeS000G000082F04LogP0 q11EdgeS000G000082F04LogP1 q11EdgeS000G000082F04LogP0_exact hBridge19
theorem q11EdgeS000G000082F04LogP2_exact : (q11EdgeS000G000082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F04LogP2 := by
  have hBridge1 : q11EdgeS000G000082F04LogP2 = N3.frac (6151839150535139862350724161316930299078700321) (13560213992989841993693717849210104100260395150625) := rfl
  have hBridge2 : q11EdgeS000G000082F04LogP1 = N3.frac (78433660825790478095889) (3682419584049303036958225) := rfl
  have hBridge3 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt4 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge8 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge10 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge9.trans hBridge8
  have hInt11 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13560213992989841993693717849210104100260395150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78433660825790478095889 : Int) * (78433660825790478095889 : Int) * (13560213992989841993693717849210104100260395150625 : Int) = (6151839150535139862350724161316930299078700321 : Int) * 3682419584049303036958225 * 3682419584049303036958225 := rfl
  have hBridge15 : (q11EdgeS000G000082F04LogP1 * (q11EdgeS000G000082F04LogY ^ 2)) = N3.frac (6151839150535139862350724161316930299078700321) (13560213992989841993693717849210104100260395150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13560213992989841993693717849210104100260395150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13560213992989841993693717849210104100260395150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6151839150535139862350724161316930299078700321 : Int) * 13560213992989841993693717849210104100260395150625 = (6151839150535139862350724161316930299078700321 : Int) * 13560213992989841993693717849210104100260395150625 := rfl
  have hBridge19 : (q11EdgeS000G000082F04LogP1 * (q11EdgeS000G000082F04LogY ^ 2)) = q11EdgeS000G000082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 1 q11EdgeS000G000082F04LogP1 q11EdgeS000G000082F04LogP2 q11EdgeS000G000082F04LogP1_exact hBridge19
theorem q11EdgeS000G000082F04LogP3_exact : (q11EdgeS000G000082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F04LogP3 := by
  have hBridge1 : q11EdgeS000G000082F04LogP3 = N3.frac (482511265387892171305484306655639998402642664492606887145700933080369) (49934397571685192602301169086583730757978189722318367712957506940707640625) := rfl
  have hBridge2 : q11EdgeS000G000082F04LogP2 = N3.frac (6151839150535139862350724161316930299078700321) (13560213992989841993693717849210104100260395150625) := rfl
  have hBridge3 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt4 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge8 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge10 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge9.trans hBridge8
  have hInt11 : (13560213992989841993693717849210104100260395150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49934397571685192602301169086583730757978189722318367712957506940707640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6151839150535139862350724161316930299078700321 : Int) * (78433660825790478095889 : Int) * (49934397571685192602301169086583730757978189722318367712957506940707640625 : Int) = (482511265387892171305484306655639998402642664492606887145700933080369 : Int) * 13560213992989841993693717849210104100260395150625 * 3682419584049303036958225 := rfl
  have hBridge15 : (q11EdgeS000G000082F04LogP2 * (q11EdgeS000G000082F04LogY ^ 2)) = N3.frac (482511265387892171305484306655639998402642664492606887145700933080369) (49934397571685192602301169086583730757978189722318367712957506940707640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49934397571685192602301169086583730757978189722318367712957506940707640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49934397571685192602301169086583730757978189722318367712957506940707640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482511265387892171305484306655639998402642664492606887145700933080369 : Int) * 49934397571685192602301169086583730757978189722318367712957506940707640625 = (482511265387892171305484306655639998402642664492606887145700933080369 : Int) * 49934397571685192602301169086583730757978189722318367712957506940707640625 := rfl
  have hBridge19 : (q11EdgeS000G000082F04LogP2 * (q11EdgeS000G000082F04LogY ^ 2)) = q11EdgeS000G000082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 2 q11EdgeS000G000082F04LogP2 q11EdgeS000G000082F04LogP3 q11EdgeS000G000082F04LogP2_exact hBridge19
theorem q11EdgeS000G000082F04LogP4_exact : (q11EdgeS000G000082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F04LogP4 := by
  have hBridge1 : q11EdgeS000G000082F04LogP4 = N3.frac (37845124934056911212155966525157566746084538206047387281418748704580425795538045698525503041) (183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625) := rfl
  have hBridge2 : q11EdgeS000G000082F04LogP3 = N3.frac (482511265387892171305484306655639998402642664492606887145700933080369) (49934397571685192602301169086583730757978189722318367712957506940707640625) := rfl
  have hBridge3 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt4 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge8 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge10 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge9.trans hBridge8
  have hInt11 : (49934397571685192602301169086583730757978189722318367712957506940707640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482511265387892171305484306655639998402642664492606887145700933080369 : Int) * (78433660825790478095889 : Int) * (183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625 : Int) = (37845124934056911212155966525157566746084538206047387281418748704580425795538045698525503041 : Int) * 49934397571685192602301169086583730757978189722318367712957506940707640625 * 3682419584049303036958225 := rfl
  have hBridge15 : (q11EdgeS000G000082F04LogP3 * (q11EdgeS000G000082F04LogY ^ 2)) = N3.frac (37845124934056911212155966525157566746084538206047387281418748704580425795538045698525503041) (183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37845124934056911212155966525157566746084538206047387281418748704580425795538045698525503041 : Int) * 183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625 = (37845124934056911212155966525157566746084538206047387281418748704580425795538045698525503041 : Int) * 183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625 := rfl
  have hBridge19 : (q11EdgeS000G000082F04LogP3 * (q11EdgeS000G000082F04LogY ^ 2)) = q11EdgeS000G000082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 3 q11EdgeS000G000082F04LogP3 q11EdgeS000G000082F04LogP4 q11EdgeS000G000082F04LogP3_exact hBridge19
theorem q11EdgeS000G000082F04LogP5_exact : (q11EdgeS000G000082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F04LogP5 := by
  have hBridge1 : q11EdgeS000G000082F04LogP5 = N3.frac (2968331692987486007557935319297208203173990543607020069215557171334088489447773595057017280526326775403755559098449) (677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625) := rfl
  have hBridge2 : q11EdgeS000G000082F04LogP4 = N3.frac (37845124934056911212155966525157566746084538206047387281418748704580425795538045698525503041) (183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625) := rfl
  have hBridge3 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt4 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge8 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge10 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge9.trans hBridge8
  have hInt11 : (183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37845124934056911212155966525157566746084538206047387281418748704580425795538045698525503041 : Int) * (78433660825790478095889 : Int) * (677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625 : Int) = (2968331692987486007557935319297208203173990543607020069215557171334088489447773595057017280526326775403755559098449 : Int) * 183879403535677514570489244255197553702620012620899280529765957451759442188850665759469016437890625 * 3682419584049303036958225 := rfl
  have hBridge15 : (q11EdgeS000G000082F04LogP4 * (q11EdgeS000G000082F04LogY ^ 2)) = N3.frac (2968331692987486007557935319297208203173990543607020069215557171334088489447773595057017280526326775403755559098449) (677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2968331692987486007557935319297208203173990543607020069215557171334088489447773595057017280526326775403755559098449 : Int) * 677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625 = (2968331692987486007557935319297208203173990543607020069215557171334088489447773595057017280526326775403755559098449 : Int) * 677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625 := rfl
  have hBridge19 : (q11EdgeS000G000082F04LogP4 * (q11EdgeS000G000082F04LogY ^ 2)) = q11EdgeS000G000082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 4 q11EdgeS000G000082F04LogP4 q11EdgeS000G000082F04LogP5 q11EdgeS000G000082F04LogP4_exact hBridge19
theorem q11EdgeS000G000082F04LogP6_exact : (q11EdgeS000G000082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F04LogP6 := by
  have hBridge1 : q11EdgeS000G000082F04LogP6 = N3.frac (232817121226224909670872205044204732951206741137148951288901204236021231960575654909109098257496834947432335702692549703096165575013176161) (2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625) := rfl
  have hBridge2 : q11EdgeS000G000082F04LogP5 = N3.frac (2968331692987486007557935319297208203173990543607020069215557171334088489447773595057017280526326775403755559098449) (677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625) := rfl
  have hBridge3 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hInt4 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge8 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge10 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge9.trans hBridge8
  have hInt11 : (677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2968331692987486007557935319297208203173990543607020069215557171334088489447773595057017280526326775403755559098449 : Int) * (78433660825790478095889 : Int) * (2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625 : Int) = (232817121226224909670872205044204732951206741137148951288901204236021231960575654909109098257496834947432335702692549703096165575013176161 : Int) * 677121116683083535391190818744932907689853500839275561987581769830864068330593066664895954236080854605689111524635244140625 * 3682419584049303036958225 := rfl
  have hBridge15 : (q11EdgeS000G000082F04LogP5 * (q11EdgeS000G000082F04LogY ^ 2)) = N3.frac (232817121226224909670872205044204732951206741137148951288901204236021231960575654909109098257496834947432335702692549703096165575013176161) (2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232817121226224909670872205044204732951206741137148951288901204236021231960575654909109098257496834947432335702692549703096165575013176161 : Int) * 2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625 = (232817121226224909670872205044204732951206741137148951288901204236021231960575654909109098257496834947432335702692549703096165575013176161 : Int) * 2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625 := rfl
  have hBridge19 : (q11EdgeS000G000082F04LogP5 * (q11EdgeS000G000082F04LogY ^ 2)) = q11EdgeS000G000082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04LogY ^ 2) 5 q11EdgeS000G000082F04LogP5 q11EdgeS000G000082F04LogP6 q11EdgeS000G000082F04LogP5_exact hBridge19
def q11EdgeS000G000082F04LogPositive : QI := ⟨((265593695571 : Rat) / 68719476736), ((4249499129199 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082F04LogPositive_exact : logPos q11EdgeS000G000082F04LogArgument q11EdgeS000G000082F04LogK = q11EdgeS000G000082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082F04LogArgument q11EdgeS000G000082F04LogK q11EdgeS000G000082F04LogDown q11EdgeS000G000082F04LogUp q11EdgeS000G000082F04LogY q11EdgeS000G000082F04LogH0 q11EdgeS000G000082F04LogP6 q11EdgeS000G000082F04LogPositive
    q11EdgeS000G000082F04LogDown_exact q11EdgeS000G000082F04LogUp_exact q11EdgeS000G000082F04LogY_exact q11EdgeS000G000082F04LogH0_exact q11EdgeS000G000082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F04LogDown = N3.frac (819451525609) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082F04LogUp = N3.frac (409725762805) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082F04LogY = N3.frac (-280060102167) (1918963153385) := rfl
  have hBridge7 : q11EdgeS000G000082F04LogH0 = N3.frac (52513303130380589255397983288094931260866352015006238090370337038204367390880831169601794576669808274360232387154060959967068) (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125) := rfl
  have hBridge8 : q11EdgeS000G000082F04LogP6 = N3.frac (232817121226224909670872205044204732951206741137148951288901204236021231960575654909109098257496834947432335702692549703096165575013176161) (2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819451525609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819451525608 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918963153385 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918963153384 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280060102167 : Int) * 1 < (0 : Int) * 1918963153385 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280060102166 rfl
  have hBridge16 : q11EdgeS000G000082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082F04LogY) = N3.frac (280060102167) (1918963153385) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280060102167) (1918963153385))
  have hInt18 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280060102167 : Int) * (52513303130380589255397983288094931260866352015006238090370337038204367390880831169601794576669808274360232387154060959967068 : Int) * (100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 : Int) = (-14706881039821028748460421655909625043713072674255233356731443569785739313715688801480556693848693019941628648908228610817323161035436356 : Int) * 1918963153385 * 52138325984597432225121693043359833892118719564624218273043796276976533261455666133196988476178225804638061587396913798828125 := rfl
  have hBridge22 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0) = N3.frac (-14706881039821028748460421655909625043713072674255233356731443569785739313715688801480556693848693019941628648908228610817323161035436356) (100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14706881039821028748460421655909625043713072674255233356731443569785739313715688801480556693848693019941628648908228610817323161035436356 : Int) * (100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 : Int) = (-29413762079642057496920843311819250087426145348510466713462887139571478627431377602961113387697386039883257297816457221634646322070872712 : Int) * 1 * 100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) = N3.frac (-29413762079642057496920843311819250087426145348510466713462887139571478627431377602961113387697386039883257297816457221634646322070872712) (100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4784827277792289324106746673359971819756092216550429042784629642333529759696948302420025747885839998275698372912151192621750537395978589717302262577779541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280060102167 : Int) * (232817121226224909670872205044204732951206741137148951288901204236021231960575654909109098257496834947432335702692549703096165575013176161 : Int) * (4784827277792289324106746673359971819756092216550429042784629642333529759696948302420025747885839998275698372912151192621750537395978589717302262577779541015625 : Int) = (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887 : Int) * 1918963153385 * 2493444060847120059673498822197382115762855453838789625293391778114863013798955441489619838944524204880371954715280554454902305219427630254150390625 := rfl
  have hBridge32 : ((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) = N3.frac (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887) (4784827277792289324106746673359971819756092216550429042784629642333529759696948302420025747885839998275698372912151192621750537395978589717302262577779541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918963153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280060102167 : Int) * (-280060102167 : Int) * (3682419584049303036958225 : Int) = (78433660825790478095889 : Int) * 1918963153385 * 1918963153385 := rfl
  have hBridge37 : (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) = N3.frac (78433660825790478095889) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082F04LogY ^ 2) = (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogY) := pow_two q11EdgeS000G000082F04LogY
  have hBridge39 : (q11EdgeS000G000082F04LogY ^ 2) = N3.frac (78433660825790478095889) (3682419584049303036958225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3682419584049303036958225 - (78433660825790478095889 : Int) * 1) * (3682419584049303036958225 : Int) = (3603985923223512558862336 : Int) * 1 * 3682419584049303036958225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2)) = N3.frac (3603985923223512558862336) (3682419584049303036958225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4784827277792289324106746673359971819756092216550429042784629642333529759696948302420025747885839998275698372912151192621750537395978589717302262577779541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3682419584049303036958225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4682912894802921079368489127485073314962949980933817350012736561862329927513421558410936872487244686900181797239067593312801234011431699723167832473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603985923223512558862336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887 : Int) * 3682419584049303036958225 * (4682912894802921079368489127485073314962949980933817350012736561862329927513421558410936872487244686900181797239067593312801234011431699723167832473600000000000 : Int) = (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887 : Int) * 4784827277792289324106746673359971819756092216550429042784629642333529759696948302420025747885839998275698372912151192621750537395978589717302262577779541015625 * (3603985923223512558862336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))) = N3.frac (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887) (4682912894802921079368489127485073314962949980933817350012736561862329927513421558410936872487244686900181797239067593312801234011431699723167832473600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4682912894802921079368489127485073314962949980933817350012736561862329927513421558410936872487244686900181797239067593312801234011431699723167832473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2341456447401460539684244563742536657481474990466908675006368280931164963756710779205468436243622343450090898619533796656400617005715849861583916236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887 : Int) * (2341456447401460539684244563742536657481474990466908675006368280931164963756710779205468436243622343450090898619533796656400617005715849861583916236800000000000 : Int) = (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887 : Int) * 1 * 4682912894802921079368489127485073314962949980933817350012736561862329927513421558410936872487244686900181797239067593312801234011431699723167832473600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2)))) = N3.frac (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887) (2341456447401460539684244563742536657481474990466908675006368280931164963756710779205468436243622343450090898619533796656400617005715849861583916236800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G000082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G000082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G000082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409725762805 : Int) * 1099511627776 - (819451525609 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G000082F04LogUp - q11EdgeS000G000082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819451525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819451525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819451525609 : Int) = (1 : Int) * 1099511627776 * (819451525609 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082F04LogUp - q11EdgeS000G000082F04LogDown) / q11EdgeS000G000082F04LogDown) = N3.frac (1) (819451525609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2341456447401460539684244563742536657481474990466908675006368280931164963756710779205468436243622343450090898619533796656400617005715849861583916236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36058429289982492311137366281635064525214714853190393595098071526339940441853345999764213918151784089131399838740820468508569501888024087868392310046720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29413762079642057496920843311819250087426145348510466713462887139571478627431377602961113387697386039883257297816457221634646322070872712 : Int) * 2341456447401460539684244563742536657481474990466908675006368280931164963756710779205468436243622343450090898619533796656400617005715849861583916236800000000000 - (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887 : Int) * 100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125) * (36058429289982492311137366281635064525214714853190393595098071526339940441853345999764213918151784089131399838740820468508569501888024087868392310046720000000000 : Int) = (-10600678449411675448640195644172564661896379643729026362751300300089466294110215665410520617585124842624468503413352395832603877695531565558299748031603302847183 : Int) * 100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 * 2341456447401460539684244563742536657481474990466908675006368280931164963756710779205468436243622343450090898619533796656400617005715849861583916236800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))))) = N3.frac (-10600678449411675448640195644172564661896379643729026362751300300089466294110215665410520617585124842624468503413352395832603877695531565558299748031603302847183) (36058429289982492311137366281635064525214714853190393595098071526339940441853345999764213918151784089131399838740820468508569501888024087868392310046720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36058429289982492311137366281635064525214714853190393595098071526339940441853345999764213918151784089131399838740820468508569501888024087868392310046720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10600678449411675448640195644172564661896379643729026362751300300089466294110215665410520617585124842624468503413352395832603877695531565558299748031603302847183 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 36058429289982492311137366281635064525214714853190393595098071526339940441853345999764213918151784089131399838740820468508569501888024087868392310046720000000000) * (1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 : Int) = (6804790680528194111113313779019425581703661384165911514620564664978062226043939519132231141248302085260595415527154760391103241413841161797579373946929261855036189880653 : Int) * 36058429289982492311137366281635064525214714853190393595098071526339940441853345999764213918151784089131399838740820468508569501888024087868392310046720000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))))) + ((q11EdgeS000G000082F04LogK : Rat) * L2.lo)) = N3.frac (6804790680528194111113313779019425581703661384165911514620564664978062226043939519132231141248302085260595415527154760391103241413841161797579373946929261855036189880653) (1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2341456447401460539684244563742536657481474990466908675006368280931164963756710779205468436243622343450090898619533796656400617005715849861583916236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29413762079642057496920843311819250087426145348510466713462887139571478627431377602961113387697386039883257297816457221634646322070872712 : Int) * 2341456447401460539684244563742536657481474990466908675006368280931164963756710779205468436243622343450090898619533796656400617005715849861583916236800000000000 + (65202786756843372522144816088680550261579911348809057057066577591509439404460023629978029156943805269057036011215517206838837647164138418020828840887 : Int) * 100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125) * (180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000 : Int) = (-53003392237017148082647098852452521631825093478361825466039906713659078521458624658765759448909007722952996505631978433435829738624476830128221423782808872739317 : Int) * 100051526443618173482493341297855804380869935994519784189780662245878411141048303758335442437632474143342833622345020477016238267626953125 * 2341456447401460539684244563742536657481474990466908675006368280931164963756710779205468436243622343450090898619533796656400617005715849861583916236800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))))) = N3.frac (-53003392237017148082647098852452521631825093478361825466039906713659078521458624658765759448909007722952996505631978433435829738624476830128221423782808872739317) (180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819451525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53003392237017148082647098852452521631825093478361825466039906713659078521458624658765759448909007722952996505631978433435829738624476830128221423782808872739317 : Int) * 819451525609 + (1 : Int) * 180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000) * (180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000 : Int) = (-53003392236797132449244106600027017207166120358495145195639355950999194590957878579204418260916265521267327643622008213135571906802532477861775876672408872739317 : Int) * 180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000 * 819451525609 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))))) + ((q11EdgeS000G000082F04LogUp - q11EdgeS000G000082F04LogDown) / q11EdgeS000G000082F04LogDown)) = N3.frac (-53003392236797132449244106600027017207166120358495145195639355950999194590957878579204418260916265521267327643622008213135571906802532477861775876672408872739317) (180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53003392236797132449244106600027017207166120358495145195639355950999194590957878579204418260916265521267327643622008213135571906802532477861775876672408872739317 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000) * (1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 : Int) = (6804790680628401579814862846397699808965867427609261500498236412976537310882280748562293475625889576196610467196972214382327748023580907539620193756912156036019097783987 : Int) * 180292146449912461555686831408175322626073574265951967975490357631699702209266729998821069590758920445656999193704102342542847509440120439341961550233600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))))) + ((q11EdgeS000G000082F04LogUp - q11EdgeS000G000082F04LogDown) / q11EdgeS000G000082F04LogDown)) + ((q11EdgeS000G000082F04LogK : Rat) * L2.hi)) = N3.frac (6804790680628401579814862846397699808965867427609261500498236412976537310882280748562293475625889576196610467196972214382327748023580907539620193756912156036019097783987) (1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249499129136 : Int) * 1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 ≤ (6804790680528194111113313779019425581703661384165911514620564664978062226043939519132231141248302085260595415527154760391103241413841161797579373946929261855036189880653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 603445506220581499392660003473856976014208211437547438114915009767498073659103071125322408484794205656314255746518567009438867866904362024638799052986479065799199817728 rfl
  have hInt115 : (6804790680528194111113313779019425581703661384165911514620564664978062226043939519132231141248302085260595415527154760391103241413841161797579373946929261855036189880653 : Int) * 1099511627776 < ((4249499129136 : Int)+1) * 1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157219986454344882987094209496605159006041537253389749145733013979569330728267339019414599237460876820804877004498057429456127342471814140810044211013520934200800182271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))))) + ((q11EdgeS000G000082F04LogK : Rat) * L2.lo))) = N3.frac (4249499129136) 1099511627776 := root129_rdn_cert (4249499129136 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249499129199 : Int)-1) * 1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 < (6804790680628401579814862846397699808965867427609261500498236412976537310882280748562293475625889576196610467196972214382327748023580907539620193756912156036019097783987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1621461987727933997668895154081927395861038807424917482765348033833581988023051662799253900618534416392663751850733133735368181441248225278609512333061891494460797222911 rfl
  have hInt119 : (6804790680628401579814862846397699808965867427609261500498236412976537310882280748562293475625889576196610467196972214382327748023580907539620193756912156036019097783987 : Int) * 1099511627776 ≤ (4249499129199 : Int) * 1760665492674926382379754212970462135020249748690937187260648023747067404387370410144737007722255082477119132751016624438894995209376176165448843264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139203504946992384710859058888534739159210941266019704495299989913485416364318747345483107103720666084455380900283490703526813768127950886839330930938108505539202777088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))))) + ((q11EdgeS000G000082F04LogUp - q11EdgeS000G000082F04LogDown) / q11EdgeS000G000082F04LogDown)) + ((q11EdgeS000G000082F04LogK : Rat) * L2.hi))) = N3.frac (4249499129199) 1099511627776 := root129_rup_cert (4249499129199 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082F04LogPositive.lo = N3.frac (265593695571) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G000082F04LogPositive.hi = N3.frac (4249499129199) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249499129136 : Int) * 68719476736 = (265593695571 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))))) + ((q11EdgeS000G000082F04LogK : Rat) * L2.lo))) = q11EdgeS000G000082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249499129199 : Int) * 1099511627776 = (4249499129199 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082F04LogY * q11EdgeS000G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F04LogY) * q11EdgeS000G000082F04LogP6) / ((1 : Rat) - (q11EdgeS000G000082F04LogY ^ 2))))) + ((q11EdgeS000G000082F04LogUp - q11EdgeS000G000082F04LogDown) / q11EdgeS000G000082F04LogDown)) + ((q11EdgeS000G000082F04LogK : Rat) * L2.hi))) = q11EdgeS000G000082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082F04LogValue : QI := ⟨((265593695571 : Rat) / 68719476736), ((4249499129199 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082F04LogValue_exact : logI q11EdgeS000G000082F04LogArgument = q11EdgeS000G000082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082F04LogArgument q11EdgeS000G000082F04LogK q11EdgeS000G000082F04LogPositive q11EdgeS000G000082F04LogValue q11EdgeS000G000082F04LogK_exact q11EdgeS000G000082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F04LogArgument = N3.frac (1907934822701652898027911875408776448852201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (1907934822701652898027911875408776448852201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1907934822701652898027911875408776448852200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F04LogPositive.lo = N3.frac (265593695571) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G000082F04LogPositive.hi = N3.frac (4249499129199) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G000082F04LogValue.lo = N3.frac (265593695571) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G000082F04LogValue.hi = N3.frac (4249499129199) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (265593695571 : Int) * 68719476736 = (265593695571 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G000082F04LogPositive.lo = q11EdgeS000G000082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249499129199 : Int) * 1099511627776 = (4249499129199 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G000082F04LogPositive.hi = q11EdgeS000G000082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082F04AtanMagnitude : Rat := ((1381280127943638335149 : Rat) / 175640710000000000)
def q11EdgeS000G000082F04AtanReduced : Rat := ((175640710000000000 : Rat) / 1381280127943638335149)
def q11EdgeS000G000082F04AtanRatio : Rat := ((175640710000000000 : Rat) / 1381280127943638335149)
def q11EdgeS000G000082F04AtanDown : Rat := ((139811613 : Rat) / 1099511627776)
def q11EdgeS000G000082F04AtanUp : Rat := ((69905807 : Rat) / 549755813888)
def q11EdgeS000G000082F04AtanIndex : Nat := 0
theorem q11EdgeS000G000082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082F04AtanArgument = q11EdgeS000G000082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082F04AtanArgument = N3.frac (1381280127943638335149) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (1381280127943638335149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1381280127943638335149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082F04AtanMagnitude = N3.frac (1381280127943638335149) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1381280127943638335149 : Int) * 175640710000000000 = (1381280127943638335149 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082F04AtanArgument = q11EdgeS000G000082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082F04AtanMagnitude = q11EdgeS000G000082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G000082F04AtanMagnitude = N3.frac (1381280127943638335149) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (1381280127943638335149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381104487233638335148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (1381280127943638335149 : Int) = (175640710000000000 : Int) * 1 * (1381280127943638335149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082F04AtanMagnitude) = N3.frac (175640710000000000) (1381280127943638335149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082F04AtanReduced = N3.frac (175640710000000000) (1381280127943638335149) := rfl
  have hInt14 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 1381280127943638335149 = (175640710000000000 : Int) * 1381280127943638335149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082F04AtanMagnitude) = q11EdgeS000G000082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082F04AtanIndex_exact : atIdx q11EdgeS000G000082F04AtanReduced = q11EdgeS000G000082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G000082F04AtanReduced = N3.frac (175640710000000000) (1381280127943638335149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1381280127943638335149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381280127943638335148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 1381280127943638335149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1379875002263638335148 rfl
  have hBridge13 : q11EdgeS000G000082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082F04AtanIndex]
theorem q11EdgeS000G000082F04AtanRatio_exact : (q11EdgeS000G000082F04AtanReduced - (q11EdgeS000G000082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082F04AtanReduced * ((q11EdgeS000G000082F04AtanIndex : Rat) / 4)) = q11EdgeS000G000082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G000082F04AtanReduced = N3.frac (175640710000000000) (1381280127943638335149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 1381280127943638335149) * (1381280127943638335149 : Int) = (175640710000000000 : Int) * 1381280127943638335149 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082F04AtanReduced - ((q11EdgeS000G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (1381280127943638335149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1381280127943638335149 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082F04AtanReduced * ((q11EdgeS000G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082F04AtanReduced * ((q11EdgeS000G000082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (1381280127943638335149 : Int) = (175640710000000000 : Int) * 1381280127943638335149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F04AtanReduced - ((q11EdgeS000G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F04AtanReduced * ((q11EdgeS000G000082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (1381280127943638335149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082F04AtanRatio = N3.frac (175640710000000000) (1381280127943638335149) := rfl
  have hInt35 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1381280127943638335149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 1381280127943638335149 = (175640710000000000 : Int) * 1381280127943638335149 := rfl
  have hBridge38 : ((q11EdgeS000G000082F04AtanReduced - ((q11EdgeS000G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F04AtanReduced * ((q11EdgeS000G000082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082F04AtanDown_exact : rdn q11EdgeS000G000082F04AtanRatio = q11EdgeS000G000082F04AtanDown := by
  have hBridge1 : q11EdgeS000G000082F04AtanRatio = N3.frac (175640710000000000) (1381280127943638335149) := rfl
  have hInt2 : 0 < (1381280127943638335149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (139811613 : Int) * 1381280127943638335149 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263185912234183714663 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((139811613 : Int)+1) * 1381280127943638335149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118094215709454620485 rfl
  have hBridge5 : (rdn q11EdgeS000G000082F04AtanRatio) = N3.frac (139811613) 1099511627776 := root129_rdn_cert (139811613 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139811613 : Int) * 1099511627776 = (139811613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082F04AtanRatio) = q11EdgeS000G000082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082F04AtanUp_exact : rup q11EdgeS000G000082F04AtanRatio = q11EdgeS000G000082F04AtanUp := by
  have hBridge1 : q11EdgeS000G000082F04AtanRatio = N3.frac (175640710000000000) (1381280127943638335149) := rfl
  have hInt2 : 0 < (1381280127943638335149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((139811614 : Int)-1) * 1381280127943638335149 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263185912234183714662 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (139811614 : Int) * 1381280127943638335149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1118094215709454620486 rfl
  have hBridge5 : (rup q11EdgeS000G000082F04AtanRatio) = N3.frac (139811614) 1099511627776 := root129_rup_cert (139811614 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F04AtanUp = N3.frac (69905807) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139811614 : Int) * 549755813888 = (69905807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082F04AtanRatio) = q11EdgeS000G000082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082F04AtanH0 : Rat := ((994166197705190032298433912070134033209346493666755616965397310462630709081362692330155131810818092657065553821160912184357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G000082F04AtanH1 : Rat := ((822355000851488022407029341085323416476673831459779733235290570734930881830097790899865945912010761 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G000082F04AtanH2 : Rat := ((136047222416674045142304040777873188920897486246727624231860599638618465557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G000082F04AtanH3 : Rat := ((16076517808461718240015443144595708310587381141431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G000082F04AtanH4 : Rat := ((13298183839835336754812015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G000082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F04AtanP1 : Rat := ((19547287129661769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G000082F04AtanP2 : Rat := ((382096434129440639953580340209361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G000082F04AtanP3 : Rat := ((7468948709148070916451549944503324348774577619609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G000082F04AtanP4 : Rat := ((145997684974433969898636826324599722095737628477158667169312028321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G000082F04AtanP5 : Rat := ((2853858668461166575847843263686107517718993084384121679909188688997935232078959849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G000082F04AtanP6 : Rat := ((55785194819884634841564426634393053965984904643115132940118537769273547159122154368663144701312881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G000082F04AtanH6_exact : hsum (-q11EdgeS000G000082F04AtanDown ^ 2) 6 0 = q11EdgeS000G000082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge8 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (-19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082F04AtanH5_exact : hsum (-q11EdgeS000G000082F04AtanDown ^ 2) 5 1 = q11EdgeS000G000082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge8 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (-19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19547287129661769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH6)) = q11EdgeS000G000082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F04AtanDown ^ 2) 5 0 q11EdgeS000G000082F04AtanH6 q11EdgeS000G000082F04AtanH5 q11EdgeS000G000082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_81413e2acc1e1e36 : q11EdgeS000G000082F04AtanH4 = N3.frac (13298183839835336754812015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanH4_exact : hsum (-q11EdgeS000G000082F04AtanDown ^ 2) 4 2 = q11EdgeS000G000082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge8 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (-19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F04AtanH4 = N3.frac (13298183839835336754812015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81413e2acc1e1e36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19547287129661769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19547287129661769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH5) = N3.frac (-19547287129661769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19547287129661769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298183839835336754812015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH5)) = N3.frac (13298183839835336754812015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298183839835336754812015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298183839835336754812015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH5)) = q11EdgeS000G000082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F04AtanDown ^ 2) 4 1 q11EdgeS000G000082F04AtanH5 q11EdgeS000G000082F04AtanH4 q11EdgeS000G000082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_049901fde0399c1f : q11EdgeS000G000082F04AtanH3 = N3.frac (16076517808461718240015443144595708310587381141431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanH3_exact : hsum (-q11EdgeS000G000082F04AtanDown ^ 2) 3 3 = q11EdgeS000G000082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge8 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (-19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F04AtanH3 = N3.frac (16076517808461718240015443144595708310587381141431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_049901fde0399c1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F04AtanH4 = N3.frac (13298183839835336754812015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81413e2acc1e1e36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19547287129661769 : Int) * (13298183839835336754812015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-28882601980032155716469057843661125261615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH4) = N3.frac (-28882601980032155716469057843661125261615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-28882601980032155716469057843661125261615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076517808461718240015443144595708310587381141431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH4)) = N3.frac (16076517808461718240015443144595708310587381141431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076517808461718240015443144595708310587381141431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076517808461718240015443144595708310587381141431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH4)) = q11EdgeS000G000082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F04AtanDown ^ 2) 3 2 q11EdgeS000G000082F04AtanH4 q11EdgeS000G000082F04AtanH3 q11EdgeS000G000082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d179658a71b4c463 : q11EdgeS000G000082F04AtanH2 = N3.frac (136047222416674045142304040777873188920897486246727624231860599638618465557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanH2_exact : hsum (-q11EdgeS000G000082F04AtanDown ^ 2) 2 4 = q11EdgeS000G000082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge8 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (-19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F04AtanH2 = N3.frac (136047222416674045142304040777873188920897486246727624231860599638618465557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d179658a71b4c463
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F04AtanH3 = N3.frac (16076517808461718240015443144595708310587381141431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_049901fde0399c1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-19547287129661769 : Int) * (16076517808461718240015443144595708310587381141431 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-314252309647121973355866307359563754762539007108700615572182651439 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH3) = N3.frac (-314252309647121973355866307359563754762539007108700615572182651439) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-314252309647121973355866307359563754762539007108700615572182651439 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047222416674045142304040777873188920897486246727624231860599638618465557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH3)) = N3.frac (136047222416674045142304040777873188920897486246727624231860599638618465557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047222416674045142304040777873188920897486246727624231860599638618465557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047222416674045142304040777873188920897486246727624231860599638618465557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH3)) = q11EdgeS000G000082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F04AtanDown ^ 2) 2 3 q11EdgeS000G000082F04AtanH3 q11EdgeS000G000082F04AtanH2 q11EdgeS000G000082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad678b5431b0e9bf : q11EdgeS000G000082F04AtanH1 = N3.frac (822355000851488022407029341085323416476673831459779733235290570734930881830097790899865945912010761) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanH1_exact : hsum (-q11EdgeS000G000082F04AtanDown ^ 2) 1 5 = q11EdgeS000G000082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge8 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (-19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F04AtanH1 = N3.frac (822355000851488022407029341085323416476673831459779733235290570734930881830097790899865945912010761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad678b5431b0e9bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F04AtanH2 = N3.frac (136047222416674045142304040777873188920897486246727624231860599638618465557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d179658a71b4c463
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-19547287129661769 : Int) * (136047222416674045142304040777873188920897486246727624231860599638618465557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2659354119771684671929984715881789136549177194398106816092207904198482940286324819186190333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH2) = N3.frac (-2659354119771684671929984715881789136549177194398106816092207904198482940286324819186190333) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2659354119771684671929984715881789136549177194398106816092207904198482940286324819186190333 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822355000851488022407029341085323416476673831459779733235290570734930881830097790899865945912010761 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH2)) = N3.frac (822355000851488022407029341085323416476673831459779733235290570734930881830097790899865945912010761) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822355000851488022407029341085323416476673831459779733235290570734930881830097790899865945912010761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822355000851488022407029341085323416476673831459779733235290570734930881830097790899865945912010761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH2)) = q11EdgeS000G000082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F04AtanDown ^ 2) 1 4 q11EdgeS000G000082F04AtanH2 q11EdgeS000G000082F04AtanH1 q11EdgeS000G000082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_442c9ea0a59e5daf : q11EdgeS000G000082F04AtanH0 = N3.frac (994166197705190032298433912070134033209346493666755616965397310462630709081362692330155131810818092657065553821160912184357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanH0_exact : hsum (-q11EdgeS000G000082F04AtanDown ^ 2) 0 6 = q11EdgeS000G000082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge8 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (-19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F04AtanH0 = N3.frac (994166197705190032298433912070134033209346493666755616965397310462630709081362692330155131810818092657065553821160912184357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_442c9ea0a59e5daf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F04AtanH1 = N3.frac (822355000851488022407029341085323416476673831459779733235290570734930881830097790899865945912010761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad678b5431b0e9bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-19547287129661769 : Int) * (822355000851488022407029341085323416476673831459779733235290570734930881830097790899865945912010761 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-5358269774719094969151025538407590236572495435474406541805518625395121167602258329202034972445757167388346872765403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH1) = N3.frac (-5358269774719094969151025538407590236572495435474406541805518625395121167602258329202034972445757167388346872765403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-5358269774719094969151025538407590236572495435474406541805518625395121167602258329202034972445757167388346872765403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994166197705190032298433912070134033209346493666755616965397310462630709081362692330155131810818092657065553821160912184357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH1)) = N3.frac (994166197705190032298433912070134033209346493666755616965397310462630709081362692330155131810818092657065553821160912184357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994166197705190032298433912070134033209346493666755616965397310462630709081362692330155131810818092657065553821160912184357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994166197705190032298433912070134033209346493666755616965397310462630709081362692330155131810818092657065553821160912184357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F04AtanDown ^ 2)) * q11EdgeS000G000082F04AtanH1)) = q11EdgeS000G000082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F04AtanDown ^ 2) 0 5 q11EdgeS000G000082F04AtanH1 q11EdgeS000G000082F04AtanH0 q11EdgeS000G000082F04AtanH1_exact hBridge33
theorem q11EdgeS000G000082F04AtanP0_exact : (q11EdgeS000G000082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_693c631ccf91c2db : q11EdgeS000G000082F04AtanP1 = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanP1_exact : (q11EdgeS000G000082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G000082F04AtanP1 = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_693c631ccf91c2db
  have hBridge2 : q11EdgeS000G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge10 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19547287129661769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F04AtanP0 * (q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19547287129661769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19547287129661769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F04AtanP0 * (q11EdgeS000G000082F04AtanDown ^ 2)) = q11EdgeS000G000082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04AtanDown ^ 2) 0 q11EdgeS000G000082F04AtanP0 q11EdgeS000G000082F04AtanP1 q11EdgeS000G000082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f58922ea75552226 : q11EdgeS000G000082F04AtanP2 = N3.frac (382096434129440639953580340209361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanP2_exact : (q11EdgeS000G000082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G000082F04AtanP2 = N3.frac (382096434129440639953580340209361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f58922ea75552226
  have hBridge2 : q11EdgeS000G000082F04AtanP1 = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_693c631ccf91c2db
  have hBridge3 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge10 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19547287129661769 : Int) * (19547287129661769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (382096434129440639953580340209361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F04AtanP1 * (q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (382096434129440639953580340209361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382096434129440639953580340209361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (382096434129440639953580340209361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F04AtanP1 * (q11EdgeS000G000082F04AtanDown ^ 2)) = q11EdgeS000G000082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04AtanDown ^ 2) 1 q11EdgeS000G000082F04AtanP1 q11EdgeS000G000082F04AtanP2 q11EdgeS000G000082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7144566b55e6fa98 : q11EdgeS000G000082F04AtanP3 = N3.frac (7468948709148070916451549944503324348774577619609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanP3_exact : (q11EdgeS000G000082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G000082F04AtanP3 = N3.frac (7468948709148070916451549944503324348774577619609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7144566b55e6fa98
  have hBridge2 : q11EdgeS000G000082F04AtanP2 = N3.frac (382096434129440639953580340209361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f58922ea75552226
  have hBridge3 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge10 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (382096434129440639953580340209361 : Int) * (19547287129661769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7468948709148070916451549944503324348774577619609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F04AtanP2 * (q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (7468948709148070916451549944503324348774577619609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7468948709148070916451549944503324348774577619609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7468948709148070916451549944503324348774577619609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F04AtanP2 * (q11EdgeS000G000082F04AtanDown ^ 2)) = q11EdgeS000G000082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04AtanDown ^ 2) 2 q11EdgeS000G000082F04AtanP2 q11EdgeS000G000082F04AtanP3 q11EdgeS000G000082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_22aa40d71d31309b : q11EdgeS000G000082F04AtanP4 = N3.frac (145997684974433969898636826324599722095737628477158667169312028321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanP4_exact : (q11EdgeS000G000082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G000082F04AtanP4 = N3.frac (145997684974433969898636826324599722095737628477158667169312028321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22aa40d71d31309b
  have hBridge2 : q11EdgeS000G000082F04AtanP3 = N3.frac (7468948709148070916451549944503324348774577619609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7144566b55e6fa98
  have hBridge3 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge10 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7468948709148070916451549944503324348774577619609 : Int) * (19547287129661769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (145997684974433969898636826324599722095737628477158667169312028321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F04AtanP3 * (q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (145997684974433969898636826324599722095737628477158667169312028321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145997684974433969898636826324599722095737628477158667169312028321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (145997684974433969898636826324599722095737628477158667169312028321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F04AtanP3 * (q11EdgeS000G000082F04AtanDown ^ 2)) = q11EdgeS000G000082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04AtanDown ^ 2) 3 q11EdgeS000G000082F04AtanP3 q11EdgeS000G000082F04AtanP4 q11EdgeS000G000082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_56bc641c440d61fe : q11EdgeS000G000082F04AtanP5 = N3.frac (2853858668461166575847843263686107517718993084384121679909188688997935232078959849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanP5_exact : (q11EdgeS000G000082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G000082F04AtanP5 = N3.frac (2853858668461166575847843263686107517718993084384121679909188688997935232078959849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56bc641c440d61fe
  have hBridge2 : q11EdgeS000G000082F04AtanP4 = N3.frac (145997684974433969898636826324599722095737628477158667169312028321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22aa40d71d31309b
  have hBridge3 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge10 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145997684974433969898636826324599722095737628477158667169312028321 : Int) * (19547287129661769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2853858668461166575847843263686107517718993084384121679909188688997935232078959849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F04AtanP4 * (q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (2853858668461166575847843263686107517718993084384121679909188688997935232078959849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2853858668461166575847843263686107517718993084384121679909188688997935232078959849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2853858668461166575847843263686107517718993084384121679909188688997935232078959849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F04AtanP4 * (q11EdgeS000G000082F04AtanDown ^ 2)) = q11EdgeS000G000082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04AtanDown ^ 2) 4 q11EdgeS000G000082F04AtanP4 q11EdgeS000G000082F04AtanP5 q11EdgeS000G000082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_67546741be728c50 : q11EdgeS000G000082F04AtanP6 = N3.frac (55785194819884634841564426634393053965984904643115132940118537769273547159122154368663144701312881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanP6_exact : (q11EdgeS000G000082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G000082F04AtanP6 = N3.frac (55785194819884634841564426634393053965984904643115132940118537769273547159122154368663144701312881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67546741be728c50
  have hBridge2 : q11EdgeS000G000082F04AtanP5 = N3.frac (2853858668461166575847843263686107517718993084384121679909188688997935232078959849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56bc641c440d61fe
  have hBridge3 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (139811613 : Int) * (139811613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19547287129661769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F04AtanDown ^ 2) = (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanDown) := pow_two q11EdgeS000G000082F04AtanDown
  have hBridge10 : (q11EdgeS000G000082F04AtanDown ^ 2) = N3.frac (19547287129661769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2853858668461166575847843263686107517718993084384121679909188688997935232078959849 : Int) * (19547287129661769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (55785194819884634841564426634393053965984904643115132940118537769273547159122154368663144701312881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F04AtanP5 * (q11EdgeS000G000082F04AtanDown ^ 2)) = N3.frac (55785194819884634841564426634393053965984904643115132940118537769273547159122154368663144701312881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55785194819884634841564426634393053965984904643115132940118537769273547159122154368663144701312881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (55785194819884634841564426634393053965984904643115132940118537769273547159122154368663144701312881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F04AtanP5 * (q11EdgeS000G000082F04AtanDown ^ 2)) = q11EdgeS000G000082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F04AtanDown ^ 2) 5 q11EdgeS000G000082F04AtanP5 q11EdgeS000G000082F04AtanP6 q11EdgeS000G000082F04AtanP5_exact hBridge19
def q11EdgeS000G000082F04AtanSeries : QI := ⟨((2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Rat) / (5005 * 2 ^ 520)), ((2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G000082F04AtanShifted : QI := ⟨((2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Rat) / (5005 * 2 ^ 520)), ((2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G000082F04AtanPositive : QI := ⟨((514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423 : Rat) / (95462799072265625 * 2 ^ 520)), ((514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G000082F04AtanValue : QI := ⟨((1726969014565 : Rat) / 1099511627776), ((1726969014567 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dbe52c3f926714d5 : q11EdgeS000G000082F04AtanSeries.lo = N3.frac (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3137ebbf658504b4 : q11EdgeS000G000082F04AtanSeries.hi = N3.frac (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanSeries_exact : atser q11EdgeS000G000082F04AtanRatio = q11EdgeS000G000082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082F04AtanRatio q11EdgeS000G000082F04AtanDown q11EdgeS000G000082F04AtanUp q11EdgeS000G000082F04AtanH0 q11EdgeS000G000082F04AtanP6 q11EdgeS000G000082F04AtanSeries
    q11EdgeS000G000082F04AtanDown_exact q11EdgeS000G000082F04AtanUp_exact q11EdgeS000G000082F04AtanH0_exact q11EdgeS000G000082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F04AtanDown = N3.frac (139811613) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082F04AtanUp = N3.frac (69905807) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082F04AtanH0 = N3.frac (994166197705190032298433912070134033209346493666755616965397310462630709081362692330155131810818092657065553821160912184357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_442c9ea0a59e5daf
  have hBridge7 : q11EdgeS000G000082F04AtanP6 = N3.frac (55785194819884634841564426634393053965984904643115132940118537769273547159122154368663144701312881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67546741be728c50
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (139811613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139811613 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (139811613 : Int) * (994166197705190032298433912070134033209346493666755616965397310462630709081362692330155131810818092657065553821160912184357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (138995979691239516887166142620425608309194299955443387284742363161642175659999066252701717518698088383967790926474820665046305537841 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanH0) = N3.frac (138995979691239516887166142620425608309194299955443387284742363161642175659999066252701717518698088383967790926474820665046305537841) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (139811613 : Int) * (55785194819884634841564426634393053965984904643115132940118537769273547159122154368663144701312881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7799418069287315271115121931174654150980396651805116081067405176723556466548436066317790914342957110287053 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanP6) = N3.frac (7799418069287315271115121931174654150980396651805116081067405176723556466548436066317790914342957110287053) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7799418069287315271115121931174654150980396651805116081067405176723556466548436066317790914342957110287053 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7799418069287315271115121931174654150980396651805116081067405176723556466548436066317790914342957110287053 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanP6) / (13 : Rat)) = N3.frac (7799418069287315271115121931174654150980396651805116081067405176723556466548436066317790914342957110287053) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((138995979691239516887166142620425608309194299955443387284742363161642175659999066252701717518698088383967790926474820665046305537841 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7799418069287315271115121931174654150980396651805116081067405176723556466548436066317790914342957110287053 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanH0) - ((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanP6) / (13 : Rat))) = N3.frac (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((138995979691239516887166142620425608309194299955443387284742363161642175659999066252701717518698088383967790926474820665046305537841 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7799418069287315271115121931174654150980396651805116081067405176723556466548436066317790914342957110287053 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2184465772727811096720099849548558399218264742182402508500301133685707759791182284509853782910011338484971484454276379610370914895742730151798571114177793613 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanH0) + ((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanP6) / (13 : Rat))) = N3.frac (2184465772727811096720099849548558399218264742182402508500301133685707759791182284509853782910011338484971484454276379610370914895742730151798571114177793613) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((69905807 : Int) * 1099511627776 - (139811613 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G000082F04AtanUp - q11EdgeS000G000082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2184465772727811096720099849548558399218264742182402508500301133685707759791182284509853782910011338484971484454276379610370914895742730151798571114177793613 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanH0) + ((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F04AtanUp - q11EdgeS000G000082F04AtanDown)) = N3.frac (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082F04AtanSeries.lo = N3.frac (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbe52c3f926714d5
  have hBridge52 : q11EdgeS000G000082F04AtanSeries.hi = N3.frac (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3137ebbf658504b4
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanH0) - ((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanP6) / (13 : Rat))) = q11EdgeS000G000082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanH0) + ((q11EdgeS000G000082F04AtanDown * q11EdgeS000G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F04AtanUp - q11EdgeS000G000082F04AtanDown)) = q11EdgeS000G000082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_33a2e28cdb32fa60 : q11EdgeS000G000082F04AtanShifted.lo = N3.frac (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d83bded49b44fabd : q11EdgeS000G000082F04AtanShifted.hi = N3.frac (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanShifted_exact : atanS q11EdgeS000G000082F04AtanReduced = q11EdgeS000G000082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082F04AtanReduced q11EdgeS000G000082F04AtanRatio q11EdgeS000G000082F04AtanIndex q11EdgeS000G000082F04AtanSeries q11EdgeS000G000082F04AtanShifted
    q11EdgeS000G000082F04AtanIndex_exact q11EdgeS000G000082F04AtanRatio_exact q11EdgeS000G000082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F04AtanSeries.lo = N3.frac (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbe52c3f926714d5
  have hBridge5 : q11EdgeS000G000082F04AtanSeries.hi = N3.frac (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3137ebbf658504b4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082F04AtanSeries.lo) = N3.frac (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082F04AtanSeries.hi) = N3.frac (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082F04AtanShifted.lo = N3.frac (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33a2e28cdb32fa60
  have hBridge17 : q11EdgeS000G000082F04AtanShifted.hi = N3.frac (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d83bded49b44fabd
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082F04AtanSeries.lo) = q11EdgeS000G000082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082F04AtanSeries.hi) = q11EdgeS000G000082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dfacdddc693f993a : q11EdgeS000G000082F04AtanPositive.lo = N3.frac (514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98b548c24e23c7a7 : q11EdgeS000G000082F04AtanPositive.hi = N3.frac (514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F04AtanPositive_exact : atanP q11EdgeS000G000082F04AtanMagnitude = q11EdgeS000G000082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082F04AtanMagnitude q11EdgeS000G000082F04AtanReduced q11EdgeS000G000082F04AtanShifted q11EdgeS000G000082F04AtanPositive
    q11EdgeS000G000082F04AtanReduced_exact q11EdgeS000G000082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F04AtanMagnitude = N3.frac (1381280127943638335149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (1381280127943638335149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381104487233638335148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082F04AtanShifted.lo = N3.frac (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33a2e28cdb32fa60
  have hBridge24 : q11EdgeS000G000082F04AtanShifted.hi = N3.frac (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d83bded49b44fabd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2184465788352162591051640967613452534333062102454136212538481743735788342716167837302780711612143384317748800109210169873011062487459848426636439072160124493 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F04AtanShifted.hi) = N3.frac (514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2184465772727811096720099849548558399218264742176396956586949900926949115904177800813598877488121399102549582468199241131128619124678031147754494139256762803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F04AtanShifted.lo) = N3.frac (514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082F04AtanPositive.lo = N3.frac (514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfacdddc693f993a
  have hBridge46 : q11EdgeS000G000082F04AtanPositive.hi = N3.frac (514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98b548c24e23c7a7
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F04AtanShifted.hi) = q11EdgeS000G000082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F04AtanShifted.lo) = q11EdgeS000G000082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082F04AtanValue_exact : atanI q11EdgeS000G000082F04AtanArgument = q11EdgeS000G000082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082F04AtanArgument q11EdgeS000G000082F04AtanMagnitude q11EdgeS000G000082F04AtanPositive q11EdgeS000G000082F04AtanValue
    q11EdgeS000G000082F04AtanMagnitude_exact q11EdgeS000G000082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F04AtanArgument = N3.frac (1381280127943638335149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (1381280127943638335149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1381280127943638335149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F04AtanPositive.lo = N3.frac (514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfacdddc693f993a
  have hBridge10 : q11EdgeS000G000082F04AtanPositive.hi = N3.frac (514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98b548c24e23c7a7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726969014565 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 187415699397719802115495546725174828563516088965613550629901342876465542682602945856899042911672354145797960645611901201902095447759594405392657769798465528901416527748661248 rfl
  have hInt13 : (514655511920773762226346102291991677710052854461866486862446564725318569513065193367685722511607406413324306606238185398767573036059598452462414042389831533604836849489312423 : Int) * 1099511627776 < ((1726969014565 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140250700452683999072824741927267846573369779843297234797376123069957450337504977086916293330150651985005796435556861906120551932483533439245527841898072071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G000082F04AtanPositive.lo) = N3.frac (1726969014565) 1099511627776 := root129_rdn_cert (1726969014565 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726969014567 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187415701199084885450591378402514447041109170809102160442813724845457266226308396831916059488973493427734916279600433210172660611549474575173671261330006207319828135344603135 rfl
  have hInt17 : (514655511921071773082597386354195068750737093489057337537782169222004588421792080385308637606295577672964022310610924447685253824855998256643863375958010814217683844442326361 : Int) * 1099511627776 ≤ (1726969014567 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140250698651318915737728910249928228095776697999808624984463741100965726793799526111899276752849512703068840801568329897849986768693653269464514350366531392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G000082F04AtanPositive.hi) = N3.frac (1726969014567) 1099511627776 := root129_rup_cert (1726969014567 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082F04AtanValue.lo = N3.frac (1726969014565) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G000082F04AtanValue.hi = N3.frac (1726969014567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726969014565 : Int) * 1099511627776 = (1726969014565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082F04AtanPositive.lo) = q11EdgeS000G000082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726969014567 : Int) * 1099511627776 = (1726969014567 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082F04AtanPositive.hi) = q11EdgeS000G000082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082F04 : EV := ⟨⟨((885277441409 : Rat) / 137438953472), ((3541109765745 : Rat) / 549755813888)⟩, ⟨((265593695571 : Rat) / 137438953472), ((4249499129199 : Rat) / 2199023255552)⟩, ⟨((1726969014565 : Rat) / 1099511627776), ((1726969014567 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G000082F04AtU_exact : edge q11EdgeS000G000082F04U q11EdgeS000G000082Y = q11EdgeS000G000082F04 := by
  refine q11Edge082_exact q11EdgeS000G000082F04U q11EdgeS000G000082Y q11EdgeS000G000082F04LogArgument q11EdgeS000G000082F04AtanArgument q11EdgeS000G000082F04LogValue q11EdgeS000G000082F04AtanValue q11EdgeS000G000082F04
    q11EdgeS000G000082F04LogArgument_exact q11EdgeS000G000082F04AtanArgument_exact q11EdgeS000G000082F04LogValue_exact q11EdgeS000G000082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F04U = N3.frac (1381280127943638335149) (200000029413683005000) := rfl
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
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (1381280127943638335149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1381280127943638335149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082F04LogValue.lo = N3.frac (265593695571) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G000082F04LogValue.hi = N3.frac (4249499129199) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (265593695571 : Int) * (137438953472 : Int) = (265593695571 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.lo) = N3.frac (265593695571) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249499129199 : Int) * (2199023255552 : Int) = (4249499129199 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.hi) = N3.frac (4249499129199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082F04AtanValue.lo = N3.frac (1726969014565) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G000082F04AtanValue.hi = N3.frac (1726969014567) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((265593695571 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (128154742099 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.lo) - (1 : Rat)) = N3.frac (128154742099) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27487794736985809964352143360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1381280127943638335149 : Int) * (128154742099 : Int) * (27487794736985809964352143360000 : Int) = (177017598563090694048749821737751 : Int) * 200000029413683005000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.lo) - (1 : Rat))) = N3.frac (177017598563090694048749821737751) (27487794736985809964352143360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (1726969014565 : Int) * (343597434212322624554401792 : Int) = (473946974790932720546875 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082F04AtanValue.lo) = N3.frac (473946974790932720546875) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27487794736985809964352143360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27487794736985809964352143360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((177017598563090694048749821737751 : Int) * 343597434212322624554401792 + (473946974790932720546875 : Int) * 27487794736985809964352143360000) * (27487794736985809964352143360000 : Int) = (177055514321073968666393571737751 : Int) * 27487794736985809964352143360000 * 343597434212322624554401792 := rfl
  have hBridge57 : ((q11EdgeS000G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F04AtanValue.lo)) = N3.frac (177055514321073968666393571737751) (27487794736985809964352143360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249499129199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050475873647 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050475873647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1381280127943638335149 : Int) * (2050475873647 : Int) * (439804715791772959429634293760000 : Int) = (2832281577096471752840446362918403 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.hi) - (1 : Rat))) = N3.frac (2832281577096471752840446362918403) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (1726969014567 : Int) * (343597434212322624554401792 : Int) = (473946974791481597765625 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082F04AtanValue.hi) = N3.frac (473946974791481597765625) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2832281577096471752840446362918403 : Int) * 343597434212322624554401792 + (473946974791481597765625 : Int) * 439804715791772959429634293760000) * (439804715791772959429634293760000 : Int) = (2832888229224204849285586362918403 : Int) * 439804715791772959429634293760000 * 343597434212322624554401792 := rfl
  have hBridge77 : ((q11EdgeS000G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F04AtanValue.hi)) = N3.frac (2832888229224204849285586362918403) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27487794736985809964352143360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7082219531272 : Int) * 27487794736985809964352143360000 ≤ (177055514321073968666393571737751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4327221037512192629483845451776 rfl
  have hInt80 : (177055514321073968666393571737751 : Int) * 1099511627776 < ((7082219531272 : Int)+1) * 27487794736985809964352143360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23160573699473617334868297908223 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F04AtanValue.lo))) = N3.frac (7082219531272) 1099511627776 := root129_rdn_cert (7082219531272 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439804715791772959429634293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7082219531490 : Int)-1) * 439804715791772959429634293760000 < (2832888229224204849285586362918403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312599084864219971486172187721727 rfl
  have hInt84 : (2832888229224204849285586362918403 : Int) * 1099511627776 ≤ (7082219531490 : Int) * 439804715791772959429634293760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127205630927552987943462106038272 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F04AtanValue.hi))) = N3.frac (7082219531490) 1099511627776 := root129_rup_cert (7082219531490 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082F04.g.lo = N3.frac (885277441409) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7082219531272 : Int) * 137438953472 = (885277441409 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F04AtanValue.lo))) = q11EdgeS000G000082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082F04.g.hi = N3.frac (3541109765745) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7082219531490 : Int) * 549755813888 = (3541109765745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F04AtanValue.hi))) = q11EdgeS000G000082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082F04.l.lo = N3.frac (265593695571) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265593695571 : Int) * 137438953472 = (265593695571 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.lo) = q11EdgeS000G000082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082F04.l.hi = N3.frac (4249499129199) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249499129199 : Int) * 2199023255552 = (4249499129199 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F04LogValue.hi) = q11EdgeS000G000082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082F04.a.lo = N3.frac (1726969014565) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726969014565 : Int) * 1099511627776 = (1726969014565 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G000082F04AtanValue.lo = q11EdgeS000G000082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082F04.a.hi = N3.frac (1726969014567) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726969014567 : Int) * 1099511627776 = (1726969014567 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G000082F04AtanValue.hi = q11EdgeS000G000082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082F04_exact : edge (q11EdgeS000G000082X + frequencyEdge 4) q11EdgeS000G000082Y = q11EdgeS000G000082F04 := by
  rw [q11EdgeS000G000082F04U_exact]
  exact q11EdgeS000G000082F04AtU_exact

end Li2Lean.P0.Q11Data
end
