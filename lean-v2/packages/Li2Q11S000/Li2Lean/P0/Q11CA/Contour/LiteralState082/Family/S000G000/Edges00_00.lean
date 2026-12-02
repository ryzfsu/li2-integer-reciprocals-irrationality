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
def q11EdgeS000G000082P00U : Rat := ((431279988228644061399 : Rat) / 200000029413683005000)
def q11EdgeS000G000082P00LogArgument : Rat := ((186002459096158369469242073237029681837201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082P00AtanArgument : Rat := ((431279988228644061399 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082P00U_exact : q11EdgeS000G000082X - pinnedEdge 0 = q11EdgeS000G000082P00U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 32 - (8 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (431279988228644061399 : Int) * 200000029413683005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G000082X - pinnedEdge 0) = N3.frac (431279988228644061399) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082P00U = N3.frac (431279988228644061399) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (431279988228644061399 : Int) * 200000029413683005000 = (431279988228644061399 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X - pinnedEdge 0) = q11EdgeS000G000082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082P00LogArgument_exact : q11EdgeS000G000082P00U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082P00LogArgument := by
  have hBridge1 : q11EdgeS000G000082P00U = N3.frac (431279988228644061399) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (431279988228644061399 : Int) * (431279988228644061399 : Int) * (40000011765474067164747918625830025000000 : Int) = (186002428246499360165142073237029681837201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082P00U * q11EdgeS000G000082P00U) = N3.frac (186002428246499360165142073237029681837201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00U ^ 2) = (q11EdgeS000G000082P00U * q11EdgeS000G000082P00U) := pow_two q11EdgeS000G000082P00U
  have hBridge8 : (q11EdgeS000G000082P00U ^ 2) = N3.frac (186002428246499360165142073237029681837201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((186002428246499360165142073237029681837201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (186002459096158369469242073237029681837201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082P00U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (186002459096158369469242073237029681837201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082P00LogArgument = N3.frac (186002459096158369469242073237029681837201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186002459096158369469242073237029681837201 : Int) * 40000011765474067164747918625830025000000 = (186002459096158369469242073237029681837201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082P00U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082P00AtanArgument_exact : q11EdgeS000G000082P00U / q11EdgeS000G000082Y = q11EdgeS000G000082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G000082P00U = N3.frac (431279988228644061399) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (431279988228644061399 : Int) * 40000005882736601 * (175640710000000000 : Int) = (431279988228644061399 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082P00U / q11EdgeS000G000082Y) = N3.frac (431279988228644061399) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082P00AtanArgument = N3.frac (431279988228644061399) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (431279988228644061399 : Int) * 175640710000000000 = (431279988228644061399 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082P00U / q11EdgeS000G000082Y) = q11EdgeS000G000082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082P00LogK : Int := 2
def q11EdgeS000G000082P00LogDown : Rat := ((159774848763 : Rat) / 137438953472)
def q11EdgeS000G000082P00LogUp : Rat := ((1278198790105 : Rat) / 1099511627776)
def q11EdgeS000G000082P00LogY : Rat := ((22335895291 : Rat) / 297213802235)
theorem q11EdgeS000G000082P00LogK_exact : logRed q11EdgeS000G000082P00LogArgument = q11EdgeS000G000082P00LogK := by
  have hBridge1 : q11EdgeS000G000082P00LogArgument = N3.frac (186002459096158369469242073237029681837201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18621415320443873134788864350021025997199 : Int) * 186002459096158369469242073237029681837201 + (86590700566819908310768609069413135790776 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082P00LogArgument.num = (186002459096158369469242073237029681837201 : Int) ∧ q11EdgeS000G000082P00LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (-18621415320443873134788864350021025997199) (86590700566819908310768609069413135790776) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186002459096158369469242073237029681837201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186002459096158369469242073237029681837201 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186002459096158369469242073237029681837201 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (186002459096158369469242073237029681837201 : Int) * 1 * (320000094123792537317983349006640200000000 : Int) = (186002459096158369469242073237029681837201 : Int) * 40000011765474067164747918625830025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082P00LogArgument / pow2z (3 : Int)) = N3.frac (186002459096158369469242073237029681837201) (320000094123792537317983349006640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (186002459096158369469242073237029681837201 : Int) * 3 ≤ (4 : Int) * 320000094123792537317983349006640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721992999206695040864207176315471754488397 rfl
  have hBridge42 : (q11EdgeS000G000082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (320000094123792537317983349006640200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320000094123792537317983349006640199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186002459096158369469242073237029681837201 : Int) * 3 < (2 : Int) * 320000094123792537317983349006640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81992810959109966228240478302191354488396 rfl
  have hBridge46 : (q11EdgeS000G000082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G000082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186002459096158369469242073237029681837201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G000082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS000G000082P00LogDown_exact : rdn (q11EdgeS000G000082P00LogArgument / pow2z q11EdgeS000G000082P00LogK) = q11EdgeS000G000082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P00LogArgument = N3.frac (186002459096158369469242073237029681837201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160000047061896268658991674503320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186002459096158369469242073237029681837201 : Int) * 1 * (160000047061896268658991674503320100000000 : Int) = (186002459096158369469242073237029681837201 : Int) * 40000011765474067164747918625830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P00LogArgument / pow2z q11EdgeS000G000082P00LogK) = N3.frac (186002459096158369469242073237029681837201) (160000047061896268658991674503320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160000047061896268658991674503320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278198790104 : Int) * 160000047061896268658991674503320100000000 ≤ (186002459096158369469242073237029681837201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57075923537080199078774005023963341694976 rfl
  have hInt18 : (186002459096158369469242073237029681837201 : Int) * 1099511627776 < ((1278198790104 : Int)+1) * 160000047061896268658991674503320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102924123524816069580217669479356758305023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082P00LogArgument / pow2z q11EdgeS000G000082P00LogK)) = N3.frac (1278198790104) 1099511627776 := root129_rdn_cert (1278198790104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P00LogDown = N3.frac (159774848763) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278198790104 : Int) * 137438953472 = (159774848763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082P00LogArgument / pow2z q11EdgeS000G000082P00LogK)) = q11EdgeS000G000082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P00LogUp_exact : rup (q11EdgeS000G000082P00LogArgument / pow2z q11EdgeS000G000082P00LogK) = q11EdgeS000G000082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P00LogArgument = N3.frac (186002459096158369469242073237029681837201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160000047061896268658991674503320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186002459096158369469242073237029681837201 : Int) * 1 * (160000047061896268658991674503320100000000 : Int) = (186002459096158369469242073237029681837201 : Int) * 40000011765474067164747918625830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P00LogArgument / pow2z q11EdgeS000G000082P00LogK) = N3.frac (186002459096158369469242073237029681837201) (160000047061896268658991674503320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160000047061896268658991674503320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278198790105 : Int)-1) * 160000047061896268658991674503320100000000 < (186002459096158369469242073237029681837201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57075923537080199078774005023963341694975 rfl
  have hInt18 : (186002459096158369469242073237029681837201 : Int) * 1099511627776 ≤ (1278198790105 : Int) * 160000047061896268658991674503320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102924123524816069580217669479356758305024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082P00LogArgument / pow2z q11EdgeS000G000082P00LogK)) = N3.frac (1278198790105) 1099511627776 := root129_rup_cert (1278198790105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P00LogUp = N3.frac (1278198790105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278198790105 : Int) * 1099511627776 = (1278198790105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082P00LogArgument / pow2z q11EdgeS000G000082P00LogK)) = q11EdgeS000G000082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P00LogY_exact : logCoordinate q11EdgeS000G000082P00LogDown = q11EdgeS000G000082P00LogY := by
  have hBridge1 : q11EdgeS000G000082P00LogDown = N3.frac (159774848763) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((159774848763 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (22335895291 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082P00LogDown - (1 : Rat)) = N3.frac (22335895291) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((159774848763 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (297213802235 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082P00LogDown + (1 : Rat)) = N3.frac (297213802235) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22335895291 : Int) * 137438953472 * (297213802235 : Int) = (22335895291 : Int) * 137438953472 * (297213802235 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082P00LogDown - (1 : Rat)) / (q11EdgeS000G000082P00LogDown + (1 : Rat))) = N3.frac (22335895291) (297213802235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082P00LogDown = ((q11EdgeS000G000082P00LogDown - (1 : Rat)) / (q11EdgeS000G000082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082P00LogDown = N3.frac (22335895291) (297213802235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt23 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22335895291 : Int) * 297213802235 = (22335895291 : Int) * 297213802235 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082P00LogDown = q11EdgeS000G000082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082P00LogH0 : Rat := ((533512404963283431859101911050614304159696609713262570730713507757348176634577465523454840409345821482029436584446084 : Rat) / 532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875)
def q11EdgeS000G000082P00LogH1 : Rat := ((2016233532481418139610993558378763081152905133825004569146935061715720166046904897860468774689 : Rat) / 6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875)
def q11EdgeS000G000082P00LogH2 : Rat := ((13703615719734013291316381746632109695588120606157871026627988287130144 : Rat) / 68241574180001317023691174188974833996831383582305747499708713449546875)
def q11EdgeS000G000082P00LogH3 : Rat := ((110847356780801462806604819304827793983223669449 : Rat) / 772522414467411671648972568746251597446307261875)
def q11EdgeS000G000082P00LogH4 : Rat := ((976186516594897244719604 : Rat) / 8745268379659583408527275)
def q11EdgeS000G000082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P00LogP1 : Rat := ((498892218450515974681 : Rat) / 88336044238985690995225)
def q11EdgeS000G000082P00LogP2 : Rat := ((248893445630477351909036508358771433051761 : Rat) / 7803256711792037087363359280265167650972800625)
def q11EdgeS000G000082P00LogP3 : Rat := ((124171003248381727742592742652678438605096469892911245238463241 : Rat) / 689308830101023404279708830191664989866983672548542904037461752015625)
def q11EdgeS000G000082P00LogP4 : Rat := ((61947947277811385619736537662602897210681832192292967801996146555190225289705201121 : Rat) / 60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625)
def q11EdgeS000G000082P00LogP5 : Rat := ((30905348845882924204834062927091248538158882315041623047230191787990355089418365259147290656182448817401 : Rat) / 5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625)
def q11EdgeS000G000082P00LogP6 : Rat := ((15418438047709625583034816027803390023059144109945955371751139651882997163904553507406740358259948104095101872954807308224081 : Rat) / 475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625)
theorem q11EdgeS000G000082P00LogH6_exact : hsum (q11EdgeS000G000082P00LogY ^ 2) 6 0 = q11EdgeS000G000082P00LogH6 := by
  have hBridge1 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt2 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge6 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge8 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082P00LogH5_exact : hsum (q11EdgeS000G000082P00LogY ^ 2) 5 1 = q11EdgeS000G000082P00LogH5 := by
  have hBridge1 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt2 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge6 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge8 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498892218450515974681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88336044238985690995225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH6)) = q11EdgeS000G000082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 5 0 q11EdgeS000G000082P00LogH6 q11EdgeS000G000082P00LogH5 q11EdgeS000G000082P00LogH6_exact hBridge32
theorem q11EdgeS000G000082P00LogH4_exact : hsum (q11EdgeS000G000082P00LogY ^ 2) 4 2 = q11EdgeS000G000082P00LogH4 := by
  have hBridge1 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt2 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge6 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge8 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P00LogH4 = N3.frac (976186516594897244719604) (8745268379659583408527275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (971696486628842600947475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498892218450515974681 : Int) * (1 : Int) * (971696486628842600947475 : Int) = (498892218450515974681 : Int) * 88336044238985690995225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH5) = N3.frac (498892218450515974681) (971696486628842600947475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (971696486628842600947475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8745268379659583408527275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 971696486628842600947475 + (498892218450515974681 : Int) * 9) * (8745268379659583408527275 : Int) = (976186516594897244719604 : Int) * 9 * 971696486628842600947475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH5)) = N3.frac (976186516594897244719604) (8745268379659583408527275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8745268379659583408527275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8745268379659583408527275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (976186516594897244719604 : Int) * 8745268379659583408527275 = (976186516594897244719604 : Int) * 8745268379659583408527275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH5)) = q11EdgeS000G000082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 4 1 q11EdgeS000G000082P00LogH5 q11EdgeS000G000082P00LogH4 q11EdgeS000G000082P00LogH5_exact hBridge32
theorem q11EdgeS000G000082P00LogH3_exact : hsum (q11EdgeS000G000082P00LogY ^ 2) 3 3 = q11EdgeS000G000082P00LogH3 := by
  have hBridge1 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt2 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge6 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge8 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P00LogH3 = N3.frac (110847356780801462806604819304827793983223669449) (772522414467411671648972568746251597446307261875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P00LogH4 = N3.frac (976186516594897244719604) (8745268379659583408527275) := rfl
  have hInt19 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8745268379659583408527275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (772522414467411671648972568746251597446307261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498892218450515974681 : Int) * (976186516594897244719604 : Int) * (772522414467411671648972568746251597446307261875 : Int) = (487011856885509713894452341077565776608346324 : Int) * 88336044238985690995225 * 8745268379659583408527275 := rfl
  have hBridge23 : ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH4) = N3.frac (487011856885509713894452341077565776608346324) (772522414467411671648972568746251597446307261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (772522414467411671648972568746251597446307261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (772522414467411671648972568746251597446307261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 772522414467411671648972568746251597446307261875 + (487011856885509713894452341077565776608346324 : Int) * 7) * (772522414467411671648972568746251597446307261875 : Int) = (110847356780801462806604819304827793983223669449 : Int) * 7 * 772522414467411671648972568746251597446307261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH4)) = N3.frac (110847356780801462806604819304827793983223669449) (772522414467411671648972568746251597446307261875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (772522414467411671648972568746251597446307261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (772522414467411671648972568746251597446307261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110847356780801462806604819304827793983223669449 : Int) * 772522414467411671648972568746251597446307261875 = (110847356780801462806604819304827793983223669449 : Int) * 772522414467411671648972568746251597446307261875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH4)) = q11EdgeS000G000082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 3 2 q11EdgeS000G000082P00LogH4 q11EdgeS000G000082P00LogH3 q11EdgeS000G000082P00LogH4_exact hBridge32
theorem q11EdgeS000G000082P00LogH2_exact : hsum (q11EdgeS000G000082P00LogY ^ 2) 2 4 = q11EdgeS000G000082P00LogH2 := by
  have hBridge1 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt2 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge6 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge8 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P00LogH2 = N3.frac (13703615719734013291316381746632109695588120606157871026627988287130144) (68241574180001317023691174188974833996831383582305747499708713449546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P00LogH3 = N3.frac (110847356780801462806604819304827793983223669449) (772522414467411671648972568746251597446307261875) := rfl
  have hInt19 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (772522414467411671648972568746251597446307261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68241574180001317023691174188974833996831383582305747499708713449546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498892218450515974681 : Int) * (110847356780801462806604819304827793983223669449 : Int) * (68241574180001317023691174188974833996831383582305747499708713449546875 : Int) = (55300883733749886578146908837142896221843889696721526686245597220769 : Int) * 88336044238985690995225 * 772522414467411671648972568746251597446307261875 := rfl
  have hBridge23 : ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH3) = N3.frac (55300883733749886578146908837142896221843889696721526686245597220769) (68241574180001317023691174188974833996831383582305747499708713449546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68241574180001317023691174188974833996831383582305747499708713449546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68241574180001317023691174188974833996831383582305747499708713449546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68241574180001317023691174188974833996831383582305747499708713449546875 + (55300883733749886578146908837142896221843889696721526686245597220769 : Int) * 5) * (68241574180001317023691174188974833996831383582305747499708713449546875 : Int) = (13703615719734013291316381746632109695588120606157871026627988287130144 : Int) * 5 * 68241574180001317023691174188974833996831383582305747499708713449546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH3)) = N3.frac (13703615719734013291316381746632109695588120606157871026627988287130144) (68241574180001317023691174188974833996831383582305747499708713449546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68241574180001317023691174188974833996831383582305747499708713449546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68241574180001317023691174188974833996831383582305747499708713449546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13703615719734013291316381746632109695588120606157871026627988287130144 : Int) * 68241574180001317023691174188974833996831383582305747499708713449546875 = (13703615719734013291316381746632109695588120606157871026627988287130144 : Int) * 68241574180001317023691174188974833996831383582305747499708713449546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH3)) = q11EdgeS000G000082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 2 3 q11EdgeS000G000082P00LogH3 q11EdgeS000G000082P00LogH2 q11EdgeS000G000082P00LogH3_exact hBridge32
theorem q11EdgeS000G000082P00LogH1_exact : hsum (q11EdgeS000G000082P00LogY ^ 2) 1 5 = q11EdgeS000G000082P00LogH1 := by
  have hBridge1 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt2 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge6 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge8 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P00LogH1 = N3.frac (2016233532481418139610993558378763081152905133825004569146935061715720166046904897860468774689) (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P00LogH2 = N3.frac (13703615719734013291316381746632109695588120606157871026627988287130144) (68241574180001317023691174188974833996831383582305747499708713449546875) := rfl
  have hInt19 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68241574180001317023691174188974833996831383582305747499708713449546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498892218450515974681 : Int) * (13703615719734013291316381746632109695588120606157871026627988287130144 : Int) * (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 : Int) = (6836627247211466053576152153317215752177504392296797095040567933565576642790080512455884064 : Int) * 88336044238985690995225 * 68241574180001317023691174188974833996831383582305747499708713449546875 := rfl
  have hBridge23 : ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH2) = N3.frac (6836627247211466053576152153317215752177504392296797095040567933565576642790080512455884064) (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 + (6836627247211466053576152153317215752177504392296797095040567933565576642790080512455884064 : Int) * 3) * (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 : Int) = (2016233532481418139610993558378763081152905133825004569146935061715720166046904897860468774689 : Int) * 3 * 6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH2)) = N3.frac (2016233532481418139610993558378763081152905133825004569146935061715720166046904897860468774689) (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2016233532481418139610993558378763081152905133825004569146935061715720166046904897860468774689 : Int) * 6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 = (2016233532481418139610993558378763081152905133825004569146935061715720166046904897860468774689 : Int) * 6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH2)) = q11EdgeS000G000082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 1 4 q11EdgeS000G000082P00LogH2 q11EdgeS000G000082P00LogH1 q11EdgeS000G000082P00LogH2_exact hBridge32
theorem q11EdgeS000G000082P00LogH0_exact : hsum (q11EdgeS000G000082P00LogY ^ 2) 0 6 = q11EdgeS000G000082P00LogH0 := by
  have hBridge1 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt2 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge6 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge8 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P00LogH0 = N3.frac (533512404963283431859101911050614304159696609713262570730713507757348176634577465523454840409345821482029436584446084) (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P00LogH1 = N3.frac (2016233532481418139610993558378763081152905133825004569146935061715720166046904897860468774689) (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875) := rfl
  have hInt19 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498892218450515974681 : Int) * (2016233532481418139610993558378763081152905133825004569146935061715720166046904897860468774689 : Int) * (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 : Int) = (1005883219933975154526343999211254094788707763034323110921749475999832429139139235275141244347259311770580617649209 : Int) * 88336044238985690995225 * 6028190715702620020672252218676337596202182888298123316155683481346463768212344452044038671875 := rfl
  have hBridge23 : ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH1) = N3.frac (1005883219933975154526343999211254094788707763034323110921749475999832429139139235275141244347259311770580617649209) (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 + (1005883219933975154526343999211254094788707763034323110921749475999832429139139235275141244347259311770580617649209 : Int) * 1) * (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 : Int) = (533512404963283431859101911050614304159696609713262570730713507757348176634577465523454840409345821482029436584446084 : Int) * 1 * 532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH1)) = N3.frac (533512404963283431859101911050614304159696609713262570730713507757348176634577465523454840409345821482029436584446084) (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (533512404963283431859101911050614304159696609713262570730713507757348176634577465523454840409345821482029436584446084 : Int) * 532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 = (533512404963283431859101911050614304159696609713262570730713507757348176634577465523454840409345821482029436584446084 : Int) * 532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P00LogY ^ 2) * q11EdgeS000G000082P00LogH1)) = q11EdgeS000G000082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 0 5 q11EdgeS000G000082P00LogH1 q11EdgeS000G000082P00LogH0 q11EdgeS000G000082P00LogH1_exact hBridge32
theorem q11EdgeS000G000082P00LogP0_exact : (q11EdgeS000G000082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P00LogP0 := by
  have hBridge1 : q11EdgeS000G000082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082P00LogP1_exact : (q11EdgeS000G000082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P00LogP1 := by
  have hBridge1 : q11EdgeS000G000082P00LogP1 = N3.frac (498892218450515974681) (88336044238985690995225) := rfl
  have hBridge2 : q11EdgeS000G000082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt4 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge8 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge10 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (498892218450515974681 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 1 * 88336044238985690995225 := rfl
  have hBridge15 : (q11EdgeS000G000082P00LogP0 * (q11EdgeS000G000082P00LogY ^ 2)) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (498892218450515974681 : Int) * 88336044238985690995225 = (498892218450515974681 : Int) * 88336044238985690995225 := rfl
  have hBridge19 : (q11EdgeS000G000082P00LogP0 * (q11EdgeS000G000082P00LogY ^ 2)) = q11EdgeS000G000082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 0 q11EdgeS000G000082P00LogP0 q11EdgeS000G000082P00LogP1 q11EdgeS000G000082P00LogP0_exact hBridge19
theorem q11EdgeS000G000082P00LogP2_exact : (q11EdgeS000G000082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P00LogP2 := by
  have hBridge1 : q11EdgeS000G000082P00LogP2 = N3.frac (248893445630477351909036508358771433051761) (7803256711792037087363359280265167650972800625) := rfl
  have hBridge2 : q11EdgeS000G000082P00LogP1 = N3.frac (498892218450515974681) (88336044238985690995225) := rfl
  have hBridge3 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt4 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge8 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge10 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge9.trans hBridge8
  have hInt11 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7803256711792037087363359280265167650972800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (498892218450515974681 : Int) * (498892218450515974681 : Int) * (7803256711792037087363359280265167650972800625 : Int) = (248893445630477351909036508358771433051761 : Int) * 88336044238985690995225 * 88336044238985690995225 := rfl
  have hBridge15 : (q11EdgeS000G000082P00LogP1 * (q11EdgeS000G000082P00LogY ^ 2)) = N3.frac (248893445630477351909036508358771433051761) (7803256711792037087363359280265167650972800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7803256711792037087363359280265167650972800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7803256711792037087363359280265167650972800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (248893445630477351909036508358771433051761 : Int) * 7803256711792037087363359280265167650972800625 = (248893445630477351909036508358771433051761 : Int) * 7803256711792037087363359280265167650972800625 := rfl
  have hBridge19 : (q11EdgeS000G000082P00LogP1 * (q11EdgeS000G000082P00LogY ^ 2)) = q11EdgeS000G000082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 1 q11EdgeS000G000082P00LogP1 q11EdgeS000G000082P00LogP2 q11EdgeS000G000082P00LogP1_exact hBridge19
theorem q11EdgeS000G000082P00LogP3_exact : (q11EdgeS000G000082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P00LogP3 := by
  have hBridge1 : q11EdgeS000G000082P00LogP3 = N3.frac (124171003248381727742592742652678438605096469892911245238463241) (689308830101023404279708830191664989866983672548542904037461752015625) := rfl
  have hBridge2 : q11EdgeS000G000082P00LogP2 = N3.frac (248893445630477351909036508358771433051761) (7803256711792037087363359280265167650972800625) := rfl
  have hBridge3 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt4 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge8 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge10 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge9.trans hBridge8
  have hInt11 : (7803256711792037087363359280265167650972800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (689308830101023404279708830191664989866983672548542904037461752015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (248893445630477351909036508358771433051761 : Int) * (498892218450515974681 : Int) * (689308830101023404279708830191664989866983672548542904037461752015625 : Int) = (124171003248381727742592742652678438605096469892911245238463241 : Int) * 7803256711792037087363359280265167650972800625 * 88336044238985690995225 := rfl
  have hBridge15 : (q11EdgeS000G000082P00LogP2 * (q11EdgeS000G000082P00LogY ^ 2)) = N3.frac (124171003248381727742592742652678438605096469892911245238463241) (689308830101023404279708830191664989866983672548542904037461752015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (689308830101023404279708830191664989866983672548542904037461752015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (689308830101023404279708830191664989866983672548542904037461752015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124171003248381727742592742652678438605096469892911245238463241 : Int) * 689308830101023404279708830191664989866983672548542904037461752015625 = (124171003248381727742592742652678438605096469892911245238463241 : Int) * 689308830101023404279708830191664989866983672548542904037461752015625 := rfl
  have hBridge19 : (q11EdgeS000G000082P00LogP2 * (q11EdgeS000G000082P00LogY ^ 2)) = q11EdgeS000G000082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 2 q11EdgeS000G000082P00LogP2 q11EdgeS000G000082P00LogP3 q11EdgeS000G000082P00LogP2_exact hBridge19
theorem q11EdgeS000G000082P00LogP4_exact : (q11EdgeS000G000082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P00LogP4 := by
  have hBridge1 : q11EdgeS000G000082P00LogP4 = N3.frac (61947947277811385619736537662602897210681832192292967801996146555190225289705201121) (60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625) := rfl
  have hBridge2 : q11EdgeS000G000082P00LogP3 = N3.frac (124171003248381727742592742652678438605096469892911245238463241) (689308830101023404279708830191664989866983672548542904037461752015625) := rfl
  have hBridge3 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt4 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge8 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge10 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge9.trans hBridge8
  have hInt11 : (689308830101023404279708830191664989866983672548542904037461752015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124171003248381727742592742652678438605096469892911245238463241 : Int) * (498892218450515974681 : Int) * (60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625 : Int) = (61947947277811385619736537662602897210681832192292967801996146555190225289705201121 : Int) * 689308830101023404279708830191664989866983672548542904037461752015625 * 88336044238985690995225 := rfl
  have hBridge15 : (q11EdgeS000G000082P00LogP3 * (q11EdgeS000G000082P00LogY ^ 2)) = N3.frac (61947947277811385619736537662602897210681832192292967801996146555190225289705201121) (60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61947947277811385619736537662602897210681832192292967801996146555190225289705201121 : Int) * 60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625 = (61947947277811385619736537662602897210681832192292967801996146555190225289705201121 : Int) * 60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625 := rfl
  have hBridge19 : (q11EdgeS000G000082P00LogP3 * (q11EdgeS000G000082P00LogY ^ 2)) = q11EdgeS000G000082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 3 q11EdgeS000G000082P00LogP3 q11EdgeS000G000082P00LogP4 q11EdgeS000G000082P00LogP3_exact hBridge19
theorem q11EdgeS000G000082P00LogP5_exact : (q11EdgeS000G000082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P00LogP5 := by
  have hBridge1 : q11EdgeS000G000082P00LogP5 = N3.frac (30905348845882924204834062927091248538158882315041623047230191787990355089418365259147290656182448817401) (5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625) := rfl
  have hBridge2 : q11EdgeS000G000082P00LogP4 = N3.frac (61947947277811385619736537662602897210681832192292967801996146555190225289705201121) (60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625) := rfl
  have hBridge3 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt4 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge8 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge10 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge9.trans hBridge8
  have hInt11 : (60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61947947277811385619736537662602897210681832192292967801996146555190225289705201121 : Int) * (498892218450515974681 : Int) * (5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625 : Int) = (30905348845882924204834062927091248538158882315041623047230191787990355089418365259147290656182448817401 : Int) * 60890815310127474956285375946225632284870534225233568850057408902489533012245903556000390625 * 88336044238985690995225 := rfl
  have hBridge15 : (q11EdgeS000G000082P00LogP4 * (q11EdgeS000G000082P00LogY ^ 2)) = N3.frac (30905348845882924204834062927091248538158882315041623047230191787990355089418365259147290656182448817401) (5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30905348845882924204834062927091248538158882315041623047230191787990355089418365259147290656182448817401 : Int) * 5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625 = (30905348845882924204834062927091248538158882315041623047230191787990355089418365259147290656182448817401 : Int) * 5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625 := rfl
  have hBridge19 : (q11EdgeS000G000082P00LogP4 * (q11EdgeS000G000082P00LogY ^ 2)) = q11EdgeS000G000082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 4 q11EdgeS000G000082P00LogP4 q11EdgeS000G000082P00LogP5 q11EdgeS000G000082P00LogP4_exact hBridge19
theorem q11EdgeS000G000082P00LogP6_exact : (q11EdgeS000G000082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P00LogP6 := by
  have hBridge1 : q11EdgeS000G000082P00LogP6 = N3.frac (15418438047709625583034816027803390023059144109945955371751139651882997163904553507406740358259948104095101872954807308224081) (475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625) := rfl
  have hBridge2 : q11EdgeS000G000082P00LogP5 = N3.frac (30905348845882924204834062927091248538158882315041623047230191787990355089418365259147290656182448817401) (5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625) := rfl
  have hBridge3 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hInt4 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge8 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge10 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge9.trans hBridge8
  have hInt11 : (5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30905348845882924204834062927091248538158882315041623047230191787990355089418365259147290656182448817401 : Int) * (498892218450515974681 : Int) * (475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625 : Int) = (15418438047709625583034816027803390023059144109945955371751139651882997163904553507406740358259948104095101872954807308224081 : Int) * 5378853754983327845500763303549525758231392948992204521412037962437862062681195215032118173383823860305645009765625 * 88336044238985690995225 := rfl
  have hBridge15 : (q11EdgeS000G000082P00LogP5 * (q11EdgeS000G000082P00LogY ^ 2)) = N3.frac (15418438047709625583034816027803390023059144109945955371751139651882997163904553507406740358259948104095101872954807308224081) (475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15418438047709625583034816027803390023059144109945955371751139651882997163904553507406740358259948104095101872954807308224081 : Int) * 475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625 = (15418438047709625583034816027803390023059144109945955371751139651882997163904553507406740358259948104095101872954807308224081 : Int) * 475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625 := rfl
  have hBridge19 : (q11EdgeS000G000082P00LogP5 * (q11EdgeS000G000082P00LogY ^ 2)) = q11EdgeS000G000082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00LogY ^ 2) 5 q11EdgeS000G000082P00LogP5 q11EdgeS000G000082P00LogP6 q11EdgeS000G000082P00LogP5_exact hBridge19
def q11EdgeS000G000082P00LogPositive : QI := ⟨((844908795689 : Rat) / 549755813888), ((422454397845 : Rat) / 274877906944)⟩
theorem q11EdgeS000G000082P00LogPositive_exact : logPos q11EdgeS000G000082P00LogArgument q11EdgeS000G000082P00LogK = q11EdgeS000G000082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082P00LogArgument q11EdgeS000G000082P00LogK q11EdgeS000G000082P00LogDown q11EdgeS000G000082P00LogUp q11EdgeS000G000082P00LogY q11EdgeS000G000082P00LogH0 q11EdgeS000G000082P00LogP6 q11EdgeS000G000082P00LogPositive
    q11EdgeS000G000082P00LogDown_exact q11EdgeS000G000082P00LogUp_exact q11EdgeS000G000082P00LogY_exact q11EdgeS000G000082P00LogH0_exact q11EdgeS000G000082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P00LogDown = N3.frac (159774848763) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G000082P00LogUp = N3.frac (1278198790105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P00LogY = N3.frac (22335895291) (297213802235) := rfl
  have hBridge7 : q11EdgeS000G000082P00LogH0 = N3.frac (533512404963283431859101911050614304159696609713262570730713507757348176634577465523454840409345821482029436584446084) (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875) := rfl
  have hBridge8 : q11EdgeS000G000082P00LogP6 = N3.frac (15418438047709625583034816027803390023059144109945955371751139651882997163904553507406740358259948104095101872954807308224081) (475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (159774848763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159774848762 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (297213802235 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297213802234 rfl
  have hInt15 : (0 : Int) * 297213802235 ≤ (22335895291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22335895291 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G000082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22335895291 : Int) * (533512404963283431859101911050614304159696609713262570730713507757348176634577465523454840409345821482029436584446084 : Int) * (158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 : Int) = (11916477213709487433560033750524516898937809216883126313830698266987445109139695039960049819950263846430987933729912411458990444 : Int) * 297213802235 * 532506521743349456704575567051403050064907901950228247619791758281348344205438326288179699164998562170258855966796875 := rfl
  have hBridge21 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0) = N3.frac (11916477213709487433560033750524516898937809216883126313830698266987445109139695039960049819950263846430987933729912411458990444) (158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11916477213709487433560033750524516898937809216883126313830698266987445109139695039960049819950263846430987933729912411458990444 : Int) * (158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 : Int) = (23832954427418974867120067501049033797875618433766252627661396533974890218279390079920099639900527692861975867459824822917980888 : Int) * 1 * 158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) = N3.frac (23832954427418974867120067501049033797875618433766252627661396533974890218279390079920099639900527692861975867459824822917980888) (158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (141220146405363503138077828283276778658874551186144429550634179956306385148846458301024239966679315732218640804441847439920060829577522644686279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22335895291 : Int) * (15418438047709625583034816027803390023059144109945955371751139651882997163904553507406740358259948104095101872954807308224081 : Int) * (141220146405363503138077828283276778658874551186144429550634179956306385148846458301024239966679315732218640804441847439920060829577522644686279296875 : Int) = (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571 : Int) * 297213802235 * 475146663255241549223531901172432032222221711002244530572327577411123742016638846829576612198274735120221900230560964614080183750244140625 := rfl
  have hBridge31 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) = N3.frac (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571) (141220146405363503138077828283276778658874551186144429550634179956306385148846458301024239966679315732218640804441847439920060829577522644686279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (297213802235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22335895291 : Int) * (22335895291 : Int) * (88336044238985690995225 : Int) = (498892218450515974681 : Int) * 297213802235 * 297213802235 := rfl
  have hBridge36 : (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) = N3.frac (498892218450515974681) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G000082P00LogY ^ 2) = (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogY) := pow_two q11EdgeS000G000082P00LogY
  have hBridge38 : (q11EdgeS000G000082P00LogY ^ 2) = N3.frac (498892218450515974681) (88336044238985690995225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 88336044238985690995225 - (498892218450515974681 : Int) * 1) * (88336044238985690995225 : Int) = (87837152020535175020544 : Int) * 1 * 88336044238985690995225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2)) = N3.frac (87837152020535175020544) (88336044238985690995225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (141220146405363503138077828283276778658874551186144429550634179956306385148846458301024239966679315732218640804441847439920060829577522644686279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88336044238985690995225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (140422582593931420912487898513505972946724455614276565453373632992439386985946257353410277664988371475117196382427207275455320898528503398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (87837152020535175020544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571 : Int) * 88336044238985690995225 * (140422582593931420912487898513505972946724455614276565453373632992439386985946257353410277664988371475117196382427207275455320898528503398400000000000 : Int) = (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571 : Int) * 141220146405363503138077828283276778658874551186144429550634179956306385148846458301024239966679315732218640804441847439920060829577522644686279296875 * (87837152020535175020544 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))) = N3.frac (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571) (140422582593931420912487898513505972946724455614276565453373632992439386985946257353410277664988371475117196382427207275455320898528503398400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (140422582593931420912487898513505972946724455614276565453373632992439386985946257353410277664988371475117196382427207275455320898528503398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (70211291296965710456243949256752986473362227807138282726686816496219693492973128676705138832494185737558598191213603637727660449264251699200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571 : Int) * (70211291296965710456243949256752986473362227807138282726686816496219693492973128676705138832494185737558598191213603637727660449264251699200000000000 : Int) = (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571 : Int) * 1 * 140422582593931420912487898513505972946724455614276565453373632992439386985946257353410277664988371475117196382427207275455320898528503398400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2)))) = N3.frac (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571) (70211291296965710456243949256752986473362227807138282726686816496219693492973128676705138832494185737558598191213603637727660449264251699200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G000082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G000082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G000082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G000082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278198790105 : Int) * 137438953472 - (159774848763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G000082P00LogUp - q11EdgeS000G000082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278198790104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (159774848763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1278198790104 : Int) = (1 : Int) * 1099511627776 * (159774848763 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G000082P00LogUp - q11EdgeS000G000082P00LogDown) / q11EdgeS000G000082P00LogDown) = N3.frac (1) (1278198790104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (70211291296965710456243949256752986473362227807138282726686816496219693492973128676705138832494185737558598191213603637727660449264251699200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2316972612799868445056050325472848553620953517635563329980664944375249885268113246331269581472308129339433740310048920045012794825720306073600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((23832954427418974867120067501049033797875618433766252627661396533974890218279390079920099639900527692861975867459824822917980888 : Int) * 70211291296965710456243949256752986473362227807138282726686816496219693492973128676705138832494185737558598191213603637727660449264251699200000000000 - (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571 : Int) * 158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625) * (2316972612799868445056050325472848553620953517635563329980664944375249885268113246331269581472308129339433740310048920045012794825720306073600000000000 : Int) = (348903140189936527559463586767858597973116658123306778463839136167981222522752964156645597797269124683528795148046174160303322083728278927626503375669 : Int) * 158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 * 70211291296965710456243949256752986473362227807138282726686816496219693492973128676705138832494185737558598191213603637727660449264251699200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))))) = N3.frac (348903140189936527559463586767858597973116658123306778463839136167981222522752964156645597797269124683528795148046174160303322083728278927626503375669) (2316972612799868445056050325472848553620953517635563329980664944375249885268113246331269581472308129339433740310048920045012794825720306073600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G000082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2316972612799868445056050325472848553620953517635563329980664944375249885268113246331269581472308129339433740310048920045012794825720306073600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((348903140189936527559463586767858597973116658123306778463839136167981222522752964156645597797269124683528795148046174160303322083728278927626503375669 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2316972612799868445056050325472848553620953517635563329980664944375249885268113246331269581472308129339433740310048920045012794825720306073600000000000) * (22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 : Int) = (34774503986168104051294048624752367263687866970927541255594668043978012420622990497199903844466880393836324675135146547048392986098479376052301904494460866701 : Int) * 2316972612799868445056050325472848553620953517635563329980664944375249885268113246331269581472308129339433740310048920045012794825720306073600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))))) + ((q11EdgeS000G000082P00LogK : Rat) * L2.lo)) = N3.frac (34774503986168104051294048624752367263687866970927541255594668043978012420622990497199903844466880393836324675135146547048392986098479376052301904494460866701) (22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (70211291296965710456243949256752986473362227807138282726686816496219693492973128676705138832494185737558598191213603637727660449264251699200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((23832954427418974867120067501049033797875618433766252627661396533974890218279390079920099639900527692861975867459824822917980888 : Int) * 70211291296965710456243949256752986473362227807138282726686816496219693492973128676705138832494185737558598191213603637727660449264251699200000000000 + (344384617784412659395480476804465064289883118339832250852392434574376815636222071859543745589718027812162163740296560811574636380702571 : Int) * 158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625) * (463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000 : Int) = (69780628037991851388847471600675739936917150563509982149929913019307496084686974605295517690802370914147543307576355372622036331348368570725525949071 : Int) * 158268288042275592851488417405228688201267341083723909201179397117715590263819854920904442725767677290930668016072916132666015625 * 70211291296965710456243949256752986473362227807138282726686816496219693492973128676705138832494185737558598191213603637727660449264251699200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))))) = N3.frac (69780628037991851388847471600675739936917150563509982149929913019307496084686974605295517690802370914147543307576355372622036331348368570725525949071) (463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278198790104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((69780628037991851388847471600675739936917150563509982149929913019307496084686974605295517690802370914147543307576355372622036331348368570725525949071 : Int) * 1278198790104 + (1 : Int) * 463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000) * (463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000 : Int) = (69780628038354388520119728420257688810345552907630208440973897759527410215486753337248820244893437179879957851820850890772685065823649282405525949071 : Int) * 463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000 * 1278198790104 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))))) + ((q11EdgeS000G000082P00LogUp - q11EdgeS000G000082P00LogDown) / q11EdgeS000G000082P00LogDown)) = N3.frac (69780628038354388520119728420257688810345552907630208440973897759527410215486753337248820244893437179879957851820850890772685065823649282405525949071) (463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G000082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((69780628038354388520119728420257688810345552907630208440973897759527410215486753337248820244893437179879957851820850890772685065823649282405525949071 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000) * (22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 : Int) = (34774503986186028026350386520836640534866804539929396342003576829768314717640980071597843328819754297239972461014079130566351684594671420236785810347365560179 : Int) * 463394522559973689011210065094569710724190703527112665996132988875049977053622649266253916294461625867886748062009784009002558965144061214720000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))))) + ((q11EdgeS000G000082P00LogUp - q11EdgeS000G000082P00LogDown) / q11EdgeS000G000082P00LogDown)) + ((q11EdgeS000G000082P00LogK : Rat) * L2.hi)) = N3.frac (34774503986186028026350386520836640534866804539929396342003576829768314717640980071597843328819754297239972461014079130566351684594671420236785810347365560179) (22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689817591378 : Int) * 22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 ≤ (34774503986168104051294048624752367263687866970927541255594668043978012420622990497199903844466880393836324675135146547048392986098479376052301904494460866701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21947473234658301875875962581716614725886652709887433222654799930514144073113431565949659479993538715387839532179415647982850416517077330489557921948265086976 rfl
  have hInt114 : (34774503986168104051294048624752367263687866970927541255594668043978012420622990497199903844466880393836324675135146547048392986098479376052301904494460866701 : Int) * 1099511627776 < ((1689817591378 : Int)+1) * 22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679212437215413407874528877979171930567971485772364921687631166900405587707986855254145026571970360192568088035905836831727657952847533510442078051734913023 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))))) + ((q11EdgeS000G000082P00LogK : Rat) * L2.lo))) = N3.frac (1689817591378) 1099511627776 := root129_rdn_cert (1689817591378 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689817591380 : Int)-1) * 22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 < (34774503986186028026350386520836640534866804539929396342003576829768314717640980071597843328819754297239972461014079130566351684594671420236785810347365560179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19028406553195088021219911989982741128942034135352068490515346022461142113567910765916322488443793467730903681159931275454790180829966233291131065734375931903 rfl
  have hInt118 : (34774503986186028026350386520836640534866804539929396342003576829768314717640980071597843328819754297239972461014079130566351684594671420236785810347365560179 : Int) * 1099511627776 ≤ (1689817591380 : Int) * 22626685671873715283750491459695786656454624195659798144342431097414549660821418421203804506565509075580407620215321484814578074469924864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3598279118678627262530579469713045527512590060307729653827085074953407547253507655287482018121715607849503939055390209359787893639958630708868934265624068096 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))))) + ((q11EdgeS000G000082P00LogUp - q11EdgeS000G000082P00LogDown) / q11EdgeS000G000082P00LogDown)) + ((q11EdgeS000G000082P00LogK : Rat) * L2.hi))) = N3.frac (1689817591380) 1099511627776 := root129_rup_cert (1689817591380 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G000082P00LogPositive.lo = N3.frac (844908795689) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G000082P00LogPositive.hi = N3.frac (422454397845) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689817591378 : Int) * 549755813888 = (844908795689 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))))) + ((q11EdgeS000G000082P00LogK : Rat) * L2.lo))) = q11EdgeS000G000082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689817591380 : Int) * 274877906944 = (422454397845 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P00LogY * q11EdgeS000G000082P00LogP6) / ((1 : Rat) - (q11EdgeS000G000082P00LogY ^ 2))))) + ((q11EdgeS000G000082P00LogUp - q11EdgeS000G000082P00LogDown) / q11EdgeS000G000082P00LogDown)) + ((q11EdgeS000G000082P00LogK : Rat) * L2.hi))) = q11EdgeS000G000082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G000082P00LogValue : QI := ⟨((844908795689 : Rat) / 549755813888), ((422454397845 : Rat) / 274877906944)⟩
theorem q11EdgeS000G000082P00LogValue_exact : logI q11EdgeS000G000082P00LogArgument = q11EdgeS000G000082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082P00LogArgument q11EdgeS000G000082P00LogK q11EdgeS000G000082P00LogPositive q11EdgeS000G000082P00LogValue q11EdgeS000G000082P00LogK_exact q11EdgeS000G000082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P00LogArgument = N3.frac (186002459096158369469242073237029681837201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (186002459096158369469242073237029681837201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186002459096158369469242073237029681837200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P00LogPositive.lo = N3.frac (844908795689) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G000082P00LogPositive.hi = N3.frac (422454397845) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G000082P00LogValue.lo = N3.frac (844908795689) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G000082P00LogValue.hi = N3.frac (422454397845) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844908795689 : Int) * 549755813888 = (844908795689 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G000082P00LogPositive.lo = q11EdgeS000G000082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422454397845 : Int) * 274877906944 = (422454397845 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G000082P00LogPositive.hi = q11EdgeS000G000082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082P00AtanMagnitude : Rat := ((431279988228644061399 : Rat) / 175640710000000000)
def q11EdgeS000G000082P00AtanReduced : Rat := ((175640710000000000 : Rat) / 431279988228644061399)
def q11EdgeS000G000082P00AtanRatio : Rat := ((175640710000000000 : Rat) / 431279988228644061399)
def q11EdgeS000G000082P00AtanDown : Rat := ((447781043 : Rat) / 1099511627776)
def q11EdgeS000G000082P00AtanUp : Rat := ((111945261 : Rat) / 274877906944)
def q11EdgeS000G000082P00AtanIndex : Nat := 0
theorem q11EdgeS000G000082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082P00AtanArgument = q11EdgeS000G000082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082P00AtanArgument = N3.frac (431279988228644061399) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (431279988228644061399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431279988228644061399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082P00AtanMagnitude = N3.frac (431279988228644061399) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (431279988228644061399 : Int) * 175640710000000000 = (431279988228644061399 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082P00AtanArgument = q11EdgeS000G000082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082P00AtanMagnitude = q11EdgeS000G000082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G000082P00AtanMagnitude = N3.frac (431279988228644061399) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (431279988228644061399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431104347518644061398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (431279988228644061399 : Int) = (175640710000000000 : Int) * 1 * (431279988228644061399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082P00AtanMagnitude) = N3.frac (175640710000000000) (431279988228644061399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082P00AtanReduced = N3.frac (175640710000000000) (431279988228644061399) := rfl
  have hInt14 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 431279988228644061399 = (175640710000000000 : Int) * 431279988228644061399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082P00AtanMagnitude) = q11EdgeS000G000082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082P00AtanIndex_exact : atIdx q11EdgeS000G000082P00AtanReduced = q11EdgeS000G000082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G000082P00AtanReduced = N3.frac (175640710000000000) (431279988228644061399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (431279988228644061399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431279988228644061398 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 431279988228644061399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429874862548644061398 rfl
  have hBridge13 : q11EdgeS000G000082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082P00AtanIndex]
theorem q11EdgeS000G000082P00AtanRatio_exact : (q11EdgeS000G000082P00AtanReduced - (q11EdgeS000G000082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082P00AtanReduced * ((q11EdgeS000G000082P00AtanIndex : Rat) / 4)) = q11EdgeS000G000082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G000082P00AtanReduced = N3.frac (175640710000000000) (431279988228644061399) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 431279988228644061399) * (431279988228644061399 : Int) = (175640710000000000 : Int) * 431279988228644061399 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082P00AtanReduced - ((q11EdgeS000G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (431279988228644061399) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 431279988228644061399 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082P00AtanReduced * ((q11EdgeS000G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082P00AtanReduced * ((q11EdgeS000G000082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (431279988228644061399 : Int) = (175640710000000000 : Int) * 431279988228644061399 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P00AtanReduced - ((q11EdgeS000G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P00AtanReduced * ((q11EdgeS000G000082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (431279988228644061399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082P00AtanRatio = N3.frac (175640710000000000) (431279988228644061399) := rfl
  have hInt35 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (431279988228644061399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 431279988228644061399 = (175640710000000000 : Int) * 431279988228644061399 := rfl
  have hBridge38 : ((q11EdgeS000G000082P00AtanReduced - ((q11EdgeS000G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P00AtanReduced * ((q11EdgeS000G000082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082P00AtanDown_exact : rdn q11EdgeS000G000082P00AtanRatio = q11EdgeS000G000082P00AtanDown := by
  have hBridge1 : q11EdgeS000G000082P00AtanRatio = N3.frac (175640710000000000) (431279988228644061399) := rfl
  have hInt2 : 0 < (431279988228644061399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (447781043 : Int) * 431279988228644061399 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1782400670999740843 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((447781043 : Int)+1) * 431279988228644061399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429497587557644320555 rfl
  have hBridge5 : (rdn q11EdgeS000G000082P00AtanRatio) = N3.frac (447781043) 1099511627776 := root129_rdn_cert (447781043 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (447781043 : Int) * 1099511627776 = (447781043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082P00AtanRatio) = q11EdgeS000G000082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082P00AtanUp_exact : rup q11EdgeS000G000082P00AtanRatio = q11EdgeS000G000082P00AtanUp := by
  have hBridge1 : q11EdgeS000G000082P00AtanRatio = N3.frac (175640710000000000) (431279988228644061399) := rfl
  have hInt2 : 0 < (431279988228644061399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((447781044 : Int)-1) * 431279988228644061399 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1782400670999740842 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (447781044 : Int) * 431279988228644061399 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429497587557644320556 rfl
  have hBridge5 : (rup q11EdgeS000G000082P00AtanRatio) = N3.frac (447781044) 1099511627776 := root129_rup_cert (447781044 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P00AtanUp = N3.frac (111945261) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (447781044 : Int) * 274877906944 = (111945261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082P00AtanRatio) = q11EdgeS000G000082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082P00AtanH0 : Rat := ((8947495332905252453056712805966965446038625181521936255491913189176341046651370929711281962754849697814846283223215085234733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G000082P00AtanH1 : Rat := ((2467064780981837538655400989121561577983781586453632307408101347929505167631104614176475264330444443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G000082P00AtanH2 : Rat := ((1224424870835367250081878674754111994614739152865583098732616115341037301213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G000082P00AtanH3 : Rat := ((144688643431028759570322356552054376904399794795439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G000082P00AtanH4 : Rat := ((13298182211190158690257295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G000082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P00AtanP1 : Rat := ((200507862470167849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G000082P00AtanP2 : Rat := ((40203402912355744589315482233286801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G000082P00AtanP3 : Rat := ((8061098381983371200804351342447170365351633426261049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G000082P00AtanP4 : Rat := ((1616313605733214365860155159221640918425063383321259205528895520813601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G000082P00AtanP5 : Rat := ((324083586167016446203324968216168990702617291070528661073236336734681351397727512114249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G000082P00AtanP6 : Rat := ((64981307124014925151418983927283515110669212215933963454354611169036578931213869799689854584515894580401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G000082P00AtanH6_exact : hsum (-q11EdgeS000G000082P00AtanDown ^ 2) 6 0 = q11EdgeS000G000082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge8 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (-200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082P00AtanH5_exact : hsum (-q11EdgeS000G000082P00AtanDown ^ 2) 5 1 = q11EdgeS000G000082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge8 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (-200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-200507862470167849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH6)) = q11EdgeS000G000082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P00AtanDown ^ 2) 5 0 q11EdgeS000G000082P00AtanH6 q11EdgeS000G000082P00AtanH5 q11EdgeS000G000082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_493643e2918d653b : q11EdgeS000G000082P00AtanH4 = N3.frac (13298182211190158690257295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanH4_exact : hsum (-q11EdgeS000G000082P00AtanDown ^ 2) 4 2 = q11EdgeS000G000082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge8 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (-200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P00AtanH4 = N3.frac (13298182211190158690257295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_493643e2918d653b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-200507862470167849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-200507862470167849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH5) = N3.frac (-200507862470167849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-200507862470167849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298182211190158690257295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH5)) = N3.frac (13298182211190158690257295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298182211190158690257295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298182211190158690257295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH5)) = q11EdgeS000G000082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P00AtanDown ^ 2) 4 1 q11EdgeS000G000082P00AtanH5 q11EdgeS000G000082P00AtanH4 q11EdgeS000G000082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff132c6dd289c2ff : q11EdgeS000G000082P00AtanH3 = N3.frac (144688643431028759570322356552054376904399794795439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanH3_exact : hsum (-q11EdgeS000G000082P00AtanDown ^ 2) 3 3 = q11EdgeS000G000082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge8 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (-200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P00AtanH3 = N3.frac (144688643431028759570322356552054376904399794795439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff132c6dd289c2ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P00AtanH4 = N3.frac (13298182211190158690257295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_493643e2918d653b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-200507862470167849 : Int) * (13298182211190158690257295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2666390089904548920269551091720219646708455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH4) = N3.frac (-2666390089904548920269551091720219646708455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2666390089904548920269551091720219646708455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688643431028759570322356552054376904399794795439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH4)) = N3.frac (144688643431028759570322356552054376904399794795439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688643431028759570322356552054376904399794795439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688643431028759570322356552054376904399794795439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH4)) = q11EdgeS000G000082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P00AtanDown ^ 2) 3 2 q11EdgeS000G000082P00AtanH4 q11EdgeS000G000082P00AtanH3 q11EdgeS000G000082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4d084d681fd6bae2 : q11EdgeS000G000082P00AtanH2 = N3.frac (1224424870835367250081878674754111994614739152865583098732616115341037301213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanH2_exact : hsum (-q11EdgeS000G000082P00AtanDown ^ 2) 2 4 = q11EdgeS000G000082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge8 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (-200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P00AtanH2 = N3.frac (1224424870835367250081878674754111994614739152865583098732616115341037301213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d084d681fd6bae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P00AtanH3 = N3.frac (144688643431028759570322356552054376904399794795439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff132c6dd289c2ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-200507862470167849 : Int) * (144688643431028759570322356552054376904399794795439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-29011210618063869298652146107370741437533844167849131396430949640711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH3) = N3.frac (-29011210618063869298652146107370741437533844167849131396430949640711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-29011210618063869298652146107370741437533844167849131396430949640711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224424870835367250081878674754111994614739152865583098732616115341037301213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH3)) = N3.frac (1224424870835367250081878674754111994614739152865583098732616115341037301213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224424870835367250081878674754111994614739152865583098732616115341037301213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224424870835367250081878674754111994614739152865583098732616115341037301213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH3)) = q11EdgeS000G000082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P00AtanDown ^ 2) 2 3 q11EdgeS000G000082P00AtanH3 q11EdgeS000G000082P00AtanH2 q11EdgeS000G000082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dda9e2f56049a67f : q11EdgeS000G000082P00AtanH1 = N3.frac (2467064780981837538655400989121561577983781586453632307408101347929505167631104614176475264330444443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanH1_exact : hsum (-q11EdgeS000G000082P00AtanDown ^ 2) 1 5 = q11EdgeS000G000082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge8 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (-200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P00AtanH1 = N3.frac (2467064780981837538655400989121561577983781586453632307408101347929505167631104614176475264330444443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dda9e2f56049a67f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P00AtanH2 = N3.frac (1224424870835367250081878674754111994614739152865583098732616115341037301213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d084d681fd6bae2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-200507862470167849 : Int) * (1224424870835367250081878674754111994614739152865583098732616115341037301213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-245506813606510849081504271114382342136868301641880731709105158615645535221100045946081300837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH2) = N3.frac (-245506813606510849081504271114382342136868301641880731709105158615645535221100045946081300837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-245506813606510849081504271114382342136868301641880731709105158615645535221100045946081300837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467064780981837538655400989121561577983781586453632307408101347929505167631104614176475264330444443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH2)) = N3.frac (2467064780981837538655400989121561577983781586453632307408101347929505167631104614176475264330444443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467064780981837538655400989121561577983781586453632307408101347929505167631104614176475264330444443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467064780981837538655400989121561577983781586453632307408101347929505167631104614176475264330444443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH2)) = q11EdgeS000G000082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P00AtanDown ^ 2) 1 4 q11EdgeS000G000082P00AtanH2 q11EdgeS000G000082P00AtanH1 q11EdgeS000G000082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee5fa714e44501c9 : q11EdgeS000G000082P00AtanH0 = N3.frac (8947495332905252453056712805966965446038625181521936255491913189176341046651370929711281962754849697814846283223215085234733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanH0_exact : hsum (-q11EdgeS000G000082P00AtanDown ^ 2) 0 6 = q11EdgeS000G000082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge8 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (-200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P00AtanH0 = N3.frac (8947495332905252453056712805966965446038625181521936255491913189176341046651370929711281962754849697814846283223215085234733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee5fa714e44501c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P00AtanH1 = N3.frac (2467064780981837538655400989121561577983781586453632307408101347929505167631104614176475264330444443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dda9e2f56049a67f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-200507862470167849 : Int) * (2467064780981837538655400989121561577983781586453632307408101347929505167631104614176475264330444443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-494665885810101047125023470698513805390631323216466321481237002963636983809680439186360827888110558207662354979313107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH1) = N3.frac (-494665885810101047125023470698513805390631323216466321481237002963636983809680439186360827888110558207662354979313107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-494665885810101047125023470698513805390631323216466321481237002963636983809680439186360827888110558207662354979313107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947495332905252453056712805966965446038625181521936255491913189176341046651370929711281962754849697814846283223215085234733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH1)) = N3.frac (8947495332905252453056712805966965446038625181521936255491913189176341046651370929711281962754849697814846283223215085234733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947495332905252453056712805966965446038625181521936255491913189176341046651370929711281962754849697814846283223215085234733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947495332905252453056712805966965446038625181521936255491913189176341046651370929711281962754849697814846283223215085234733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P00AtanDown ^ 2)) * q11EdgeS000G000082P00AtanH1)) = q11EdgeS000G000082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P00AtanDown ^ 2) 0 5 q11EdgeS000G000082P00AtanH1 q11EdgeS000G000082P00AtanH0 q11EdgeS000G000082P00AtanH1_exact hBridge33
theorem q11EdgeS000G000082P00AtanP0_exact : (q11EdgeS000G000082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G000082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cdeefb9b49799972 : q11EdgeS000G000082P00AtanP1 = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanP1_exact : (q11EdgeS000G000082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G000082P00AtanP1 = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdeefb9b49799972
  have hBridge2 : q11EdgeS000G000082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge10 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (200507862470167849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P00AtanP0 * (q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200507862470167849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (200507862470167849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P00AtanP0 * (q11EdgeS000G000082P00AtanDown ^ 2)) = q11EdgeS000G000082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00AtanDown ^ 2) 0 q11EdgeS000G000082P00AtanP0 q11EdgeS000G000082P00AtanP1 q11EdgeS000G000082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f9e7a93127452310 : q11EdgeS000G000082P00AtanP2 = N3.frac (40203402912355744589315482233286801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanP2_exact : (q11EdgeS000G000082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G000082P00AtanP2 = N3.frac (40203402912355744589315482233286801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9e7a93127452310
  have hBridge2 : q11EdgeS000G000082P00AtanP1 = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdeefb9b49799972
  have hBridge3 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge10 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200507862470167849 : Int) * (200507862470167849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (40203402912355744589315482233286801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P00AtanP1 * (q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (40203402912355744589315482233286801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40203402912355744589315482233286801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (40203402912355744589315482233286801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P00AtanP1 * (q11EdgeS000G000082P00AtanDown ^ 2)) = q11EdgeS000G000082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00AtanDown ^ 2) 1 q11EdgeS000G000082P00AtanP1 q11EdgeS000G000082P00AtanP2 q11EdgeS000G000082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68827b49f5c33b54 : q11EdgeS000G000082P00AtanP3 = N3.frac (8061098381983371200804351342447170365351633426261049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanP3_exact : (q11EdgeS000G000082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G000082P00AtanP3 = N3.frac (8061098381983371200804351342447170365351633426261049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68827b49f5c33b54
  have hBridge2 : q11EdgeS000G000082P00AtanP2 = N3.frac (40203402912355744589315482233286801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9e7a93127452310
  have hBridge3 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge10 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40203402912355744589315482233286801 : Int) * (200507862470167849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8061098381983371200804351342447170365351633426261049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P00AtanP2 * (q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (8061098381983371200804351342447170365351633426261049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8061098381983371200804351342447170365351633426261049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8061098381983371200804351342447170365351633426261049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P00AtanP2 * (q11EdgeS000G000082P00AtanDown ^ 2)) = q11EdgeS000G000082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00AtanDown ^ 2) 2 q11EdgeS000G000082P00AtanP2 q11EdgeS000G000082P00AtanP3 q11EdgeS000G000082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_579f9f65fd39df04 : q11EdgeS000G000082P00AtanP4 = N3.frac (1616313605733214365860155159221640918425063383321259205528895520813601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanP4_exact : (q11EdgeS000G000082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G000082P00AtanP4 = N3.frac (1616313605733214365860155159221640918425063383321259205528895520813601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_579f9f65fd39df04
  have hBridge2 : q11EdgeS000G000082P00AtanP3 = N3.frac (8061098381983371200804351342447170365351633426261049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68827b49f5c33b54
  have hBridge3 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge10 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8061098381983371200804351342447170365351633426261049 : Int) * (200507862470167849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1616313605733214365860155159221640918425063383321259205528895520813601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P00AtanP3 * (q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (1616313605733214365860155159221640918425063383321259205528895520813601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1616313605733214365860155159221640918425063383321259205528895520813601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1616313605733214365860155159221640918425063383321259205528895520813601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P00AtanP3 * (q11EdgeS000G000082P00AtanDown ^ 2)) = q11EdgeS000G000082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00AtanDown ^ 2) 3 q11EdgeS000G000082P00AtanP3 q11EdgeS000G000082P00AtanP4 q11EdgeS000G000082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aaadee594e90c25e : q11EdgeS000G000082P00AtanP5 = N3.frac (324083586167016446203324968216168990702617291070528661073236336734681351397727512114249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanP5_exact : (q11EdgeS000G000082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G000082P00AtanP5 = N3.frac (324083586167016446203324968216168990702617291070528661073236336734681351397727512114249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aaadee594e90c25e
  have hBridge2 : q11EdgeS000G000082P00AtanP4 = N3.frac (1616313605733214365860155159221640918425063383321259205528895520813601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_579f9f65fd39df04
  have hBridge3 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge10 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1616313605733214365860155159221640918425063383321259205528895520813601 : Int) * (200507862470167849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (324083586167016446203324968216168990702617291070528661073236336734681351397727512114249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P00AtanP4 * (q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (324083586167016446203324968216168990702617291070528661073236336734681351397727512114249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324083586167016446203324968216168990702617291070528661073236336734681351397727512114249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (324083586167016446203324968216168990702617291070528661073236336734681351397727512114249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P00AtanP4 * (q11EdgeS000G000082P00AtanDown ^ 2)) = q11EdgeS000G000082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00AtanDown ^ 2) 4 q11EdgeS000G000082P00AtanP4 q11EdgeS000G000082P00AtanP5 q11EdgeS000G000082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a33199f986c15c8 : q11EdgeS000G000082P00AtanP6 = N3.frac (64981307124014925151418983927283515110669212215933963454354611169036578931213869799689854584515894580401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanP6_exact : (q11EdgeS000G000082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G000082P00AtanP6 = N3.frac (64981307124014925151418983927283515110669212215933963454354611169036578931213869799689854584515894580401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9a33199f986c15c8
  have hBridge2 : q11EdgeS000G000082P00AtanP5 = N3.frac (324083586167016446203324968216168990702617291070528661073236336734681351397727512114249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aaadee594e90c25e
  have hBridge3 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (447781043 : Int) * (447781043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (200507862470167849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P00AtanDown ^ 2) = (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanDown) := pow_two q11EdgeS000G000082P00AtanDown
  have hBridge10 : (q11EdgeS000G000082P00AtanDown ^ 2) = N3.frac (200507862470167849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324083586167016446203324968216168990702617291070528661073236336734681351397727512114249 : Int) * (200507862470167849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (64981307124014925151418983927283515110669212215933963454354611169036578931213869799689854584515894580401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P00AtanP5 * (q11EdgeS000G000082P00AtanDown ^ 2)) = N3.frac (64981307124014925151418983927283515110669212215933963454354611169036578931213869799689854584515894580401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64981307124014925151418983927283515110669212215933963454354611169036578931213869799689854584515894580401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (64981307124014925151418983927283515110669212215933963454354611169036578931213869799689854584515894580401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P00AtanP5 * (q11EdgeS000G000082P00AtanDown ^ 2)) = q11EdgeS000G000082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P00AtanDown ^ 2) 5 q11EdgeS000G000082P00AtanP5 q11EdgeS000G000082P00AtanP6 q11EdgeS000G000082P00AtanP5_exact hBridge19
def q11EdgeS000G000082P00AtanSeries : QI := ⟨((62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Rat) / (45045 * 2 ^ 520)), ((62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G000082P00AtanShifted : QI := ⟨((62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Rat) / (45045 * 2 ^ 520)), ((62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G000082P00AtanPositive : QI := ⟨((4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G000082P00AtanValue : QI := ⟨((1726661045159 : Rat) / 1099511627776), ((1726661045161 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3d28f2dd2aab713e : q11EdgeS000G000082P00AtanSeries.lo = N3.frac (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b56a27a3d786599 : q11EdgeS000G000082P00AtanSeries.hi = N3.frac (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanSeries_exact : atser q11EdgeS000G000082P00AtanRatio = q11EdgeS000G000082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082P00AtanRatio q11EdgeS000G000082P00AtanDown q11EdgeS000G000082P00AtanUp q11EdgeS000G000082P00AtanH0 q11EdgeS000G000082P00AtanP6 q11EdgeS000G000082P00AtanSeries
    q11EdgeS000G000082P00AtanDown_exact q11EdgeS000G000082P00AtanUp_exact q11EdgeS000G000082P00AtanH0_exact q11EdgeS000G000082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P00AtanDown = N3.frac (447781043) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082P00AtanUp = N3.frac (111945261) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G000082P00AtanH0 = N3.frac (8947495332905252453056712805966965446038625181521936255491913189176341046651370929711281962754849697814846283223215085234733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee5fa714e44501c9
  have hBridge7 : q11EdgeS000G000082P00AtanP6 = N3.frac (64981307124014925151418983927283515110669212215933963454354611169036578931213869799689854584515894580401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9a33199f986c15c8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (447781043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447781043 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (447781043 : Int) * (8947495332905252453056712805966965446038625181521936255491913189176341046651370929711281962754849697814846283223215085234733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (4006518792405946163608043398407344410972135802067956943863683365914838304793262532285997526149453750995766689586364652679742642566519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanH0) = N3.frac (4006518792405946163608043398407344410972135802067956943863683365914838304793262532285997526149453750995766689586364652679742642566519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (447781043 : Int) * (64981307124014925151418983927283515110669212215933963454354611169036578931213869799689854584515894580401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29097397479494733531869325552959248552961720274039251374714790681130648618970771874971324162372858925290007138243 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanP6) = N3.frac (29097397479494733531869325552959248552961720274039251374714790681130648618970771874971324162372858925290007138243) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29097397479494733531869325552959248552961720274039251374714790681130648618970771874971324162372858925290007138243 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (29097397479494733531869325552959248552961720274039251374714790681130648618970771874971324162372858925290007138243 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanP6) / (13 : Rat)) = N3.frac (29097397479494733531869325552959248552961720274039251374714790681130648618970771874971324162372858925290007138243) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((4006518792405946163608043398407344410972135802067956943863683365914838304793262532285997526149453750995766689586364652679742642566519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (29097397479494733531869325552959248552961720274039251374714790681130648618970771874971324162372858925290007138243 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanH0) - ((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanP6) / (13 : Rat))) = N3.frac (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((4006518792405946163608043398407344410972135802067956943863683365914838304793262532285997526149453750995766689586364652679742642566519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (29097397479494733531869325552959248552961720274039251374714790681130648618970771874971324162372858925290007138243 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (62966592193840046206703174698941093942211729666426541848920206540314925869703745656146935660151756579394464888505958630124943418020555569411056923845415589467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanH0) + ((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanP6) / (13 : Rat))) = N3.frac (62966592193840046206703174698941093942211729666426541848920206540314925869703745656146935660151756579394464888505958630124943418020555569411056923845415589467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((111945261 : Int) * 1099511627776 - (447781043 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G000082P00AtanUp - q11EdgeS000G000082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((62966592193840046206703174698941093942211729666426541848920206540314925869703745656146935660151756579394464888505958630124943418020555569411056923845415589467 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanH0) + ((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P00AtanUp - q11EdgeS000G000082P00AtanDown)) = N3.frac (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082P00AtanSeries.lo = N3.frac (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d28f2dd2aab713e
  have hBridge52 : q11EdgeS000G000082P00AtanSeries.hi = N3.frac (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b56a27a3d786599
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanH0) - ((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanP6) / (13 : Rat))) = q11EdgeS000G000082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanH0) + ((q11EdgeS000G000082P00AtanDown * q11EdgeS000G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P00AtanUp - q11EdgeS000G000082P00AtanDown)) = q11EdgeS000G000082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_261a79960d916858 : q11EdgeS000G000082P00AtanShifted.lo = N3.frac (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_243bf952490c2a8c : q11EdgeS000G000082P00AtanShifted.hi = N3.frac (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanShifted_exact : atanS q11EdgeS000G000082P00AtanReduced = q11EdgeS000G000082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082P00AtanReduced q11EdgeS000G000082P00AtanRatio q11EdgeS000G000082P00AtanIndex q11EdgeS000G000082P00AtanSeries q11EdgeS000G000082P00AtanShifted
    q11EdgeS000G000082P00AtanIndex_exact q11EdgeS000G000082P00AtanRatio_exact q11EdgeS000G000082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P00AtanSeries.lo = N3.frac (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d28f2dd2aab713e
  have hBridge5 : q11EdgeS000G000082P00AtanSeries.hi = N3.frac (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b56a27a3d786599
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082P00AtanSeries.lo) = N3.frac (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082P00AtanSeries.hi) = N3.frac (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082P00AtanShifted.lo = N3.frac (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_261a79960d916858
  have hBridge17 : q11EdgeS000G000082P00AtanShifted.hi = N3.frac (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_243bf952490c2a8c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082P00AtanSeries.lo) = q11EdgeS000G000082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082P00AtanSeries.hi) = q11EdgeS000G000082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_33fe0e0c138fdd64 : q11EdgeS000G000082P00AtanPositive.lo = N3.frac (4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5f68907eef0ff55 : q11EdgeS000G000082P00AtanPositive.hi = N3.frac (4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P00AtanPositive_exact : atanP q11EdgeS000G000082P00AtanMagnitude = q11EdgeS000G000082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082P00AtanMagnitude q11EdgeS000G000082P00AtanReduced q11EdgeS000G000082P00AtanShifted q11EdgeS000G000082P00AtanPositive
    q11EdgeS000G000082P00AtanReduced_exact q11EdgeS000G000082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P00AtanMagnitude = N3.frac (431279988228644061399) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (431279988228644061399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431104347518644061398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082P00AtanShifted.lo = N3.frac (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_261a79960d916858
  have hBridge24 : q11EdgeS000G000082P00AtanShifted.hi = N3.frac (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_243bf952490c2a8c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (62966592334459209655687044761525141158244905908872145185263832030765651116028615631283278018470944991889460729400362742488704746346009633884597735467256567387 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P00AtanShifted.hi) = N3.frac (4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (62966592193840046206703174698941093942211528021462008950416830685888843862111273631425436568139729805895044653111029162675849866744110325498704664095947565477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P00AtanShifted.lo) = N3.frac (4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082P00AtanPositive.lo = N3.frac (4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33fe0e0c138fdd64
  have hBridge46 : q11EdgeS000G000082P00AtanPositive.hi = N3.frac (4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5f68907eef0ff55
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P00AtanShifted.hi) = q11EdgeS000G000082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P00AtanShifted.lo) = q11EdgeS000G000082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082P00AtanValue_exact : atanI q11EdgeS000G000082P00AtanArgument = q11EdgeS000G000082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082P00AtanArgument q11EdgeS000G000082P00AtanMagnitude q11EdgeS000G000082P00AtanPositive q11EdgeS000G000082P00AtanValue
    q11EdgeS000G000082P00AtanMagnitude_exact q11EdgeS000G000082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P00AtanArgument = N3.frac (431279988228644061399) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (431279988228644061399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431279988228644061399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P00AtanPositive.lo = N3.frac (4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33fe0e0c138fdd64
  have hBridge10 : q11EdgeS000G000082P00AtanPositive.hi = N3.frac (4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5f68907eef0ff55
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1726661045159 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1693257721103447873254735841057585122153212769325921859347125310567027211733929952109622800929669644022246619745599667003790106677975942849570290958523316160112748749737951232 rfl
  have hInt13 : (4631073603254079457831910485736167056704981317846412011689226695589063575736002895073431637270643231386815012631337121973047569151929748670618206984081538775150326384173343057 : Int) * 1099511627776 < ((1726661045159 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1255739877550186337440146756814398954078760049954275209498371882950779725447041354384715225246737411154987193984919200968413719744212207752173379546745522239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G000082P00AtanPositive.lo) = N3.frac (1726661045159) 1099511627776 := root129_rdn_cert (1726661045159 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1726661045161 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1693257737315733623270598326153645917251823596920383911658525756952775672113835270455508550132343221921217183796252674955211001305582024069530712972301166265878453218101428223 rfl
  have hInt17 : (4631073603256761555538172042295997576071139472937201110999426457629817222351400374289003800341144554273389684636232854559950066171624554529880507340850898355252359861211405999 : Int) * 1099511627776 ≤ (1726661045161 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1255739861337900587424284271718338158980149222359813157186971436565031265067136036038829476044063833256016629934266193016992825116606126532212957532967672134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G000082P00AtanPositive.hi) = N3.frac (1726661045161) 1099511627776 := root129_rup_cert (1726661045161 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082P00AtanValue.lo = N3.frac (1726661045159) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G000082P00AtanValue.hi = N3.frac (1726661045161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726661045159 : Int) * 1099511627776 = (1726661045159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082P00AtanPositive.lo) = q11EdgeS000G000082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726661045161 : Int) * 1099511627776 = (1726661045161 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082P00AtanPositive.hi) = q11EdgeS000G000082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082P00 : EV := ⟨⟨((-547509091747 : Rat) / 1099511627776), ((-17109659117 : Rat) / 34359738368)⟩, ⟨((844908795689 : Rat) / 1099511627776), ((422454397845 : Rat) / 549755813888)⟩, ⟨((1726661045159 : Rat) / 1099511627776), ((1726661045161 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G000082P00AtU_exact : edge q11EdgeS000G000082P00U q11EdgeS000G000082Y = q11EdgeS000G000082P00 := by
  refine q11Edge082_exact q11EdgeS000G000082P00U q11EdgeS000G000082Y q11EdgeS000G000082P00LogArgument q11EdgeS000G000082P00AtanArgument q11EdgeS000G000082P00LogValue q11EdgeS000G000082P00AtanValue q11EdgeS000G000082P00
    q11EdgeS000G000082P00LogArgument_exact q11EdgeS000G000082P00AtanArgument_exact q11EdgeS000G000082P00LogValue_exact q11EdgeS000G000082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P00U = N3.frac (431279988228644061399) (200000029413683005000) := rfl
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
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (431279988228644061399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431279988228644061399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082P00LogValue.lo = N3.frac (844908795689) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G000082P00LogValue.hi = N3.frac (422454397845) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844908795689 : Int) * (1099511627776 : Int) = (844908795689 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.lo) = N3.frac (844908795689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (422454397845 : Int) * (549755813888 : Int) = (422454397845 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.hi) = N3.frac (422454397845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082P00AtanValue.lo = N3.frac (1726661045159) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G000082P00AtanValue.hi = N3.frac (1726661045161) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844908795689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254602832087 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.lo) - (1 : Rat)) = N3.frac (-254602832087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (431279988228644061399 : Int) * (-254602832087 : Int) * (219902357895886479714817146880000 : Int) = (-109805106425460800528059315309713 : Int) * 200000029413683005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.lo) - (1 : Rat))) = N3.frac (-109805106425460800528059315309713) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (1726661045159 : Int) * (343597434212322624554401792 : Int) = (473862456095420035765625 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082P00AtanValue.lo) = N3.frac (473862456095420035765625) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-109805106425460800528059315309713 : Int) * 343597434212322624554401792 + (473862456095420035765625 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (-109501834453559731705169315309713 : Int) * 219902357895886479714817146880000 * 343597434212322624554401792 := rfl
  have hBridge57 : ((q11EdgeS000G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P00AtanValue.lo)) = N3.frac (-109501834453559731705169315309713) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((422454397845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127301416043 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.hi) - (1 : Rat)) = N3.frac (-127301416043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (109951178947943239857408573440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (431279988228644061399 : Int) * (-127301416043 : Int) * (109951178947943239857408573440000 : Int) = (-54902553212514760269915335624157 : Int) * 200000029413683005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.hi) - (1 : Rat))) = N3.frac (-54902553212514760269915335624157) (109951178947943239857408573440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (26430571862486355734953984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (1726661045161 : Int) * (26430571862486355734953984 : Int) = (36450958161228377921875 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082P00AtanValue.hi) = N3.frac (36450958161228377921875) (26430571862486355734953984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (109951178947943239857408573440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (26430571862486355734953984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (109951178947943239857408573440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-54902553212514760269915335624157 : Int) * 26430571862486355734953984 + (36450958161228377921875 : Int) * 109951178947943239857408573440000) * (109951178947943239857408573440000 : Int) = (-54750917226564050217760335624157 : Int) * 109951178947943239857408573440000 * 26430571862486355734953984 := rfl
  have hBridge77 : ((q11EdgeS000G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P00AtanValue.hi)) = N3.frac (-54750917226564050217760335624157) (109951178947943239857408573440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-547509091747 : Int) * 219902357895886479714817146880000 ≤ (-109501834453559731705169315309713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109000411280125676580756585971712 rfl
  have hInt80 : (-109501834453559731705169315309713 : Int) * 1099511627776 < ((-547509091747 : Int)+1) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110901946615760803134060560908287 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P00AtanValue.lo))) = N3.frac (-547509091747) 1099511627776 := root129_rdn_cert (-547509091747 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (109951178947943239857408573440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-547509091744 : Int)-1) * 109951178947943239857408573440000 < (-54750917226564050217760335624157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71889647689377466345586235015167 rfl
  have hInt84 : (-54750917226564050217760335624157 : Int) * 1099511627776 ≤ (-547509091744 : Int) * 109951178947943239857408573440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38061531258565773511822338424832 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P00AtanValue.hi))) = N3.frac (-547509091744) 1099511627776 := root129_rup_cert (-547509091744 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082P00.g.lo = N3.frac (-547509091747) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-547509091747 : Int) * 1099511627776 = (-547509091747 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P00AtanValue.lo))) = q11EdgeS000G000082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082P00.g.hi = N3.frac (-17109659117) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-547509091744 : Int) * 34359738368 = (-17109659117 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P00AtanValue.hi))) = q11EdgeS000G000082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082P00.l.lo = N3.frac (844908795689) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844908795689 : Int) * 1099511627776 = (844908795689 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.lo) = q11EdgeS000G000082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082P00.l.hi = N3.frac (422454397845) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (422454397845 : Int) * 549755813888 = (422454397845 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P00LogValue.hi) = q11EdgeS000G000082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082P00.a.lo = N3.frac (1726661045159) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726661045159 : Int) * 1099511627776 = (1726661045159 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G000082P00AtanValue.lo = q11EdgeS000G000082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082P00.a.hi = N3.frac (1726661045161) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726661045161 : Int) * 1099511627776 = (1726661045161 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G000082P00AtanValue.hi = q11EdgeS000G000082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082P00_exact : edge (q11EdgeS000G000082X - pinnedEdge 0) q11EdgeS000G000082Y = q11EdgeS000G000082P00 := by
  rw [q11EdgeS000G000082P00U_exact]
  exact q11EdgeS000G000082P00AtU_exact

end Li2Lean.P0.Q11Data
end
