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
def q11EdgeS000G000082F00U : Rat := ((581280010288906315149 : Rat) / 200000029413683005000)
def q11EdgeS000G000082F00LogArgument : Rat := ((337886481211130040905314601912973306892201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082F00AtanArgument : Rat := ((83040001469843759307 : Rat) / 25091530000000000)
theorem q11EdgeS000G000082F00U_exact : q11EdgeS000G000082X + frequencyEdge 0 = q11EdgeS000G000082F00U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 2 + (1 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (581280010288906315149 : Int) * 200000029413683005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G000082X + frequencyEdge 0) = N3.frac (581280010288906315149) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082F00U = N3.frac (581280010288906315149) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581280010288906315149 : Int) * 200000029413683005000 = (581280010288906315149 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X + frequencyEdge 0) = q11EdgeS000G000082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082F00LogArgument_exact : q11EdgeS000G000082F00U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082F00LogArgument := by
  have hBridge1 : q11EdgeS000G000082F00U = N3.frac (581280010288906315149) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581280010288906315149 : Int) * (581280010288906315149 : Int) * (40000011765474067164747918625830025000000 : Int) = (337886450361471031601214601912973306892201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082F00U * q11EdgeS000G000082F00U) = N3.frac (337886450361471031601214601912973306892201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00U ^ 2) = (q11EdgeS000G000082F00U * q11EdgeS000G000082F00U) := pow_two q11EdgeS000G000082F00U
  have hBridge8 : (q11EdgeS000G000082F00U ^ 2) = N3.frac (337886450361471031601214601912973306892201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((337886450361471031601214601912973306892201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (337886481211130040905314601912973306892201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082F00U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (337886481211130040905314601912973306892201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082F00LogArgument = N3.frac (337886481211130040905314601912973306892201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (337886481211130040905314601912973306892201 : Int) * 40000011765474067164747918625830025000000 = (337886481211130040905314601912973306892201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082F00U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082F00AtanArgument_exact : q11EdgeS000G000082F00U / q11EdgeS000G000082Y = q11EdgeS000G000082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G000082F00U = N3.frac (581280010288906315149) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581280010288906315149 : Int) * 40000005882736601 * (25091530000000000 : Int) = (83040001469843759307 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082F00U / q11EdgeS000G000082Y) = N3.frac (83040001469843759307) (25091530000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082F00AtanArgument = N3.frac (83040001469843759307) (25091530000000000) := rfl
  have hInt10 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83040001469843759307 : Int) * 25091530000000000 = (83040001469843759307 : Int) * 25091530000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082F00U / q11EdgeS000G000082Y) = q11EdgeS000G000082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082F00LogK : Int := 3
def q11EdgeS000G000082F00LogDown : Rat := ((580484383883 : Rat) / 549755813888)
def q11EdgeS000G000082F00LogUp : Rat := ((1160968767767 : Rat) / 1099511627776)
def q11EdgeS000G000082F00LogY : Rat := ((30728569995 : Rat) / 1130240197771)
theorem q11EdgeS000G000082F00LogK_exact : logRed q11EdgeS000G000082F00LogArgument = q11EdgeS000G000082F00LogK := by
  have hBridge1 : q11EdgeS000G000082F00LogArgument = N3.frac (337886481211130040905314601912973306892201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3602903400728415703897658114647465947801 : Int) * 337886481211130040905314601912973306892201 + (-30434299853544317051931432843255394253048 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082F00LogArgument.num = (337886481211130040905314601912973306892201 : Int) ∧ q11EdgeS000G000082F00LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (3602903400728415703897658114647465947801) (-30434299853544317051931432843255394253048) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 337886481211130040905314601912973306892201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (337886481211130040905314601912973306892201 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 337886481211130040905314601912973306892201 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (337886481211130040905314601912973306892201 : Int) * 1 * (320000094123792537317983349006640200000000 : Int) = (337886481211130040905314601912973306892201 : Int) * 40000011765474067164747918625830025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082F00LogArgument / pow2z (3 : Int)) = N3.frac (337886481211130040905314601912973306892201) (320000094123792537317983349006640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (337886481211130040905314601912973306892201 : Int) * 3 ≤ (4 : Int) * 320000094123792537317983349006640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266340932861780026555989590287640879323397 rfl
  have hBridge42 : (q11EdgeS000G000082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (320000094123792537317983349006640200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320000094123792537317983349006640199999999 rfl
  have hInt45 : (2 : Int) * 320000094123792537317983349006640200000000 ≤ (337886481211130040905314601912973306892201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373659255385805048079977107725639520676603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G000082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 337886481211130040905314601912973306892201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G000082F00LogDown_exact : rdn (q11EdgeS000G000082F00LogArgument / pow2z q11EdgeS000G000082F00LogK) = q11EdgeS000G000082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F00LogArgument = N3.frac (337886481211130040905314601912973306892201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320000094123792537317983349006640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (337886481211130040905314601912973306892201 : Int) * 1 * (320000094123792537317983349006640200000000 : Int) = (337886481211130040905314601912973306892201 : Int) * 40000011765474067164747918625830025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F00LogArgument / pow2z q11EdgeS000G000082F00LogK) = N3.frac (337886481211130040905314601912973306892201) (320000094123792537317983349006640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320000094123792537317983349006640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160968767766 : Int) * 320000094123792537317983349006640200000000 ≤ (337886481211130040905314601912973306892201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50991691530223430369731007361728069374976 rfl
  have hInt18 : (337886481211130040905314601912973306892201 : Int) * 1099511627776 < ((1160968767766 : Int)+1) * 320000094123792537317983349006640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269008402593569106948252341644912130625023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082F00LogArgument / pow2z q11EdgeS000G000082F00LogK)) = N3.frac (1160968767766) 1099511627776 := root129_rdn_cert (1160968767766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F00LogDown = N3.frac (580484383883) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160968767766 : Int) * 549755813888 = (580484383883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082F00LogArgument / pow2z q11EdgeS000G000082F00LogK)) = q11EdgeS000G000082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F00LogUp_exact : rup (q11EdgeS000G000082F00LogArgument / pow2z q11EdgeS000G000082F00LogK) = q11EdgeS000G000082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F00LogArgument = N3.frac (337886481211130040905314601912973306892201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320000094123792537317983349006640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (337886481211130040905314601912973306892201 : Int) * 1 * (320000094123792537317983349006640200000000 : Int) = (337886481211130040905314601912973306892201 : Int) * 40000011765474067164747918625830025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F00LogArgument / pow2z q11EdgeS000G000082F00LogK) = N3.frac (337886481211130040905314601912973306892201) (320000094123792537317983349006640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320000094123792537317983349006640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160968767767 : Int)-1) * 320000094123792537317983349006640200000000 < (337886481211130040905314601912973306892201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50991691530223430369731007361728069374975 rfl
  have hInt18 : (337886481211130040905314601912973306892201 : Int) * 1099511627776 ≤ (1160968767767 : Int) * 320000094123792537317983349006640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269008402593569106948252341644912130625024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082F00LogArgument / pow2z q11EdgeS000G000082F00LogK)) = N3.frac (1160968767767) 1099511627776 := root129_rup_cert (1160968767767 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F00LogUp = N3.frac (1160968767767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160968767767 : Int) * 1099511627776 = (1160968767767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082F00LogArgument / pow2z q11EdgeS000G000082F00LogK)) = q11EdgeS000G000082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F00LogY_exact : logCoordinate q11EdgeS000G000082F00LogDown = q11EdgeS000G000082F00LogY := by
  have hBridge1 : q11EdgeS000G000082F00LogDown = N3.frac (580484383883) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((580484383883 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30728569995 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082F00LogDown - (1 : Rat)) = N3.frac (30728569995) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((580484383883 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1130240197771 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082F00LogDown + (1 : Rat)) = N3.frac (1130240197771) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30728569995 : Int) * 549755813888 * (1130240197771 : Int) = (30728569995 : Int) * 549755813888 * (1130240197771 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082F00LogDown - (1 : Rat)) / (q11EdgeS000G000082F00LogDown + (1 : Rat))) = N3.frac (30728569995) (1130240197771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082F00LogDown = ((q11EdgeS000G000082F00LogDown - (1 : Rat)) / (q11EdgeS000G000082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082F00LogDown = N3.frac (30728569995) (1130240197771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt23 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30728569995 : Int) * 1130240197771 = (30728569995 : Int) * 1130240197771 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082F00LogDown = q11EdgeS000G000082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082F00LogH0 : Rat := ((262002392530620555098428919151046715860791488332500941703552139485946697074712202793280746501723059149048694851069880315452 : Rat) / 261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477)
def q11EdgeS000G000082F00LogH1 : Rat := ((205139544993771243769417299038724910102302994022164932376616048896084327472007961091887768951977677 : Rat) / 615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391)
def q11EdgeS000G000082F00LogH2 : Rat := ((160599648122178917975592159978429041266731648926120426837844433899887588192 : Rat) / 802574255945205019346056083722062891897192668481223869686186618773859196585)
def q11EdgeS000G000082F00LogH3 : Rat := ((17960790236911240653077465583927871592632374073991 : Rat) / 125653248848789949389728069311437338055362057327037)
def q11EdgeS000G000082F00LogH4 : Rat := ((14060370156357159655753076 : Rat) / 126466847561085490143475659)
def q11EdgeS000G000082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F00LogP1 : Rat := ((944245013937614300025 : Rat) / 1277442904657429193368441)
def q11EdgeS000G000082F00LogP2 : Rat := ((891598646346045423711304626261370715000625 : Rat) / 1631860374659609732334130770278406987731974770481)
def q11EdgeS000G000082F00LogP3 : Rat := ((841887576245779704307856248951057557015183783775469776812515625 : Rat) / 2084608457000532517781963853823539978953747190860321739444640568243790121)
def q11EdgeS000G000082F00LogP4 : Rat := ((794948146166100578590738434607884693256118424912735720208808961442437938393750390625 : Rat) / 2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361)
def q11EdgeS000G000082F00LogP5 : Rat := ((750625823356290290614419116245024450398860596474512979017191404523127971112098698651018548465429697265625 : Rat) / 3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201)
def q11EdgeS000G000082F00LogP6 : Rat := ((708774691036993535039883373421374030202247685553002272261761094561410661076806511722782933903368962617871546090681640869140625 : Rat) / 4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641)
theorem q11EdgeS000G000082F00LogH6_exact : hsum (q11EdgeS000G000082F00LogY ^ 2) 6 0 = q11EdgeS000G000082F00LogH6 := by
  have hBridge1 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt2 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge6 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge8 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082F00LogH5_exact : hsum (q11EdgeS000G000082F00LogY ^ 2) 5 1 = q11EdgeS000G000082F00LogH5 := by
  have hBridge1 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt2 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge6 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge8 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (944245013937614300025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1277442904657429193368441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH6)) = q11EdgeS000G000082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 5 0 q11EdgeS000G000082F00LogH6 q11EdgeS000G000082F00LogH5 q11EdgeS000G000082F00LogH6_exact hBridge32
theorem q11EdgeS000G000082F00LogH4_exact : hsum (q11EdgeS000G000082F00LogY ^ 2) 4 2 = q11EdgeS000G000082F00LogH4 := by
  have hBridge1 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt2 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge6 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge8 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F00LogH4 = N3.frac (14060370156357159655753076) (126466847561085490143475659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14051871951231721127052851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (944245013937614300025 : Int) * (1 : Int) * (14051871951231721127052851 : Int) = (944245013937614300025 : Int) * 1277442904657429193368441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH5) = N3.frac (944245013937614300025) (14051871951231721127052851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14051871951231721127052851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126466847561085490143475659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14051871951231721127052851 + (944245013937614300025 : Int) * 9) * (126466847561085490143475659 : Int) = (14060370156357159655753076 : Int) * 9 * 14051871951231721127052851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH5)) = N3.frac (14060370156357159655753076) (126466847561085490143475659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126466847561085490143475659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126466847561085490143475659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14060370156357159655753076 : Int) * 126466847561085490143475659 = (14060370156357159655753076 : Int) * 126466847561085490143475659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH5)) = q11EdgeS000G000082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 4 1 q11EdgeS000G000082F00LogH5 q11EdgeS000G000082F00LogH4 q11EdgeS000G000082F00LogH5_exact hBridge32
theorem q11EdgeS000G000082F00LogH3_exact : hsum (q11EdgeS000G000082F00LogY ^ 2) 3 3 = q11EdgeS000G000082F00LogH3 := by
  have hBridge1 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt2 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge6 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge8 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F00LogH3 = N3.frac (17960790236911240653077465583927871592632374073991) (125653248848789949389728069311437338055362057327037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F00LogH4 = N3.frac (14060370156357159655753076) (126466847561085490143475659) := rfl
  have hInt19 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126466847561085490143475659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17950464121255707055675438473062476865051722475291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (944245013937614300025 : Int) * (14060370156357159655753076 : Int) * (17950464121255707055675438473062476865051722475291 : Int) = (1475159379361942486003872980770675368664514100 : Int) * 1277442904657429193368441 * 126466847561085490143475659 := rfl
  have hBridge23 : ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH4) = N3.frac (1475159379361942486003872980770675368664514100) (17950464121255707055675438473062476865051722475291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17950464121255707055675438473062476865051722475291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125653248848789949389728069311437338055362057327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17950464121255707055675438473062476865051722475291 + (1475159379361942486003872980770675368664514100 : Int) * 7) * (125653248848789949389728069311437338055362057327037 : Int) = (17960790236911240653077465583927871592632374073991 : Int) * 7 * 17950464121255707055675438473062476865051722475291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH4)) = N3.frac (17960790236911240653077465583927871592632374073991) (125653248848789949389728069311437338055362057327037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125653248848789949389728069311437338055362057327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125653248848789949389728069311437338055362057327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17960790236911240653077465583927871592632374073991 : Int) * 125653248848789949389728069311437338055362057327037 = (17960790236911240653077465583927871592632374073991 : Int) * 125653248848789949389728069311437338055362057327037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH4)) = q11EdgeS000G000082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 3 2 q11EdgeS000G000082F00LogH4 q11EdgeS000G000082F00LogH3 q11EdgeS000G000082F00LogH4_exact hBridge32
theorem q11EdgeS000G000082F00LogH2_exact : hsum (q11EdgeS000G000082F00LogY ^ 2) 2 4 = q11EdgeS000G000082F00LogH2 := by
  have hBridge1 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt2 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge6 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge8 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F00LogH2 = N3.frac (160599648122178917975592159978429041266731648926120426837844433899887588192) (802574255945205019346056083722062891897192668481223869686186618773859196585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F00LogH3 = N3.frac (17960790236911240653077465583927871592632374073991) (125653248848789949389728069311437338055362057327037) := rfl
  have hInt19 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125653248848789949389728069311437338055362057327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160514851189041003869211216744412578379438533696244773937237323754771839317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (944245013937614300025 : Int) * (17960790236911240653077465583927871592632374073991 : Int) * (160514851189041003869211216744412578379438533696244773937237323754771839317 : Int) = (16959386627582821276188646803292577458623045975130580121422029023149775 : Int) * 1277442904657429193368441 * 125653248848789949389728069311437338055362057327037 := rfl
  have hBridge23 : ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH3) = N3.frac (16959386627582821276188646803292577458623045975130580121422029023149775) (160514851189041003869211216744412578379438533696244773937237323754771839317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160514851189041003869211216744412578379438533696244773937237323754771839317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (802574255945205019346056083722062891897192668481223869686186618773859196585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160514851189041003869211216744412578379438533696244773937237323754771839317 + (16959386627582821276188646803292577458623045975130580121422029023149775 : Int) * 5) * (802574255945205019346056083722062891897192668481223869686186618773859196585 : Int) = (160599648122178917975592159978429041266731648926120426837844433899887588192 : Int) * 5 * 160514851189041003869211216744412578379438533696244773937237323754771839317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH3)) = N3.frac (160599648122178917975592159978429041266731648926120426837844433899887588192) (802574255945205019346056083722062891897192668481223869686186618773859196585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (802574255945205019346056083722062891897192668481223869686186618773859196585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (802574255945205019346056083722062891897192668481223869686186618773859196585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160599648122178917975592159978429041266731648926120426837844433899887588192 : Int) * 802574255945205019346056083722062891897192668481223869686186618773859196585 = (160599648122178917975592159978429041266731648926120426837844433899887588192 : Int) * 802574255945205019346056083722062891897192668481223869686186618773859196585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH3)) = q11EdgeS000G000082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 2 3 q11EdgeS000G000082F00LogH3 q11EdgeS000G000082F00LogH2 q11EdgeS000G000082F00LogH3_exact hBridge32
theorem q11EdgeS000G000082F00LogH1_exact : hsum (q11EdgeS000G000082F00LogY ^ 2) 1 5 = q11EdgeS000G000082F00LogH1 := by
  have hBridge1 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt2 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge6 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge8 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F00LogH1 = N3.frac (205139544993771243769417299038724910102302994022164932376616048896084327472007961091887768951977677) (615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F00LogH2 = N3.frac (160599648122178917975592159978429041266731648926120426837844433899887588192) (802574255945205019346056083722062891897192668481223869686186618773859196585) := rfl
  have hInt19 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (802574255945205019346056083722062891897192668481223869686186618773859196585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205048557743583542098626982811942694176560872946004415704932182248087409434318893590832872430794797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (944245013937614300025 : Int) * (160599648122178917975592159978429041266731648926120426837844433899887588192 : Int) * (205048557743583542098626982811942694176560872946004415704932182248087409434318893590832872430794797 : Int) = (30329083395900556930105408927405308580707025386838890561288882665639345896355833684965507060960 : Int) * 1277442904657429193368441 * 802574255945205019346056083722062891897192668481223869686186618773859196585 := rfl
  have hBridge23 : ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH2) = N3.frac (30329083395900556930105408927405308580707025386838890561288882665639345896355833684965507060960) (205048557743583542098626982811942694176560872946004415704932182248087409434318893590832872430794797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205048557743583542098626982811942694176560872946004415704932182248087409434318893590832872430794797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205048557743583542098626982811942694176560872946004415704932182248087409434318893590832872430794797 + (30329083395900556930105408927405308580707025386838890561288882665639345896355833684965507060960 : Int) * 3) * (615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391 : Int) = (205139544993771243769417299038724910102302994022164932376616048896084327472007961091887768951977677 : Int) * 3 * 205048557743583542098626982811942694176560872946004415704932182248087409434318893590832872430794797 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH2)) = N3.frac (205139544993771243769417299038724910102302994022164932376616048896084327472007961091887768951977677) (615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205139544993771243769417299038724910102302994022164932376616048896084327472007961091887768951977677 : Int) * 615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391 = (205139544993771243769417299038724910102302994022164932376616048896084327472007961091887768951977677 : Int) * 615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH2)) = q11EdgeS000G000082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 1 4 q11EdgeS000G000082F00LogH2 q11EdgeS000G000082F00LogH1 q11EdgeS000G000082F00LogH2_exact hBridge32
theorem q11EdgeS000G000082F00LogH0_exact : hsum (q11EdgeS000G000082F00LogY ^ 2) 0 6 = q11EdgeS000G000082F00LogH0 := by
  have hBridge1 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt2 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge6 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge8 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F00LogH0 = N3.frac (262002392530620555098428919151046715860791488332500941703552139485946697074712202793280746501723059149048694851069880315452) (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F00LogH1 = N3.frac (205139544993771243769417299038724910102302994022164932376616048896084327472007961091887768951977677) (615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391) := rfl
  have hInt19 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (944245013937614300025 : Int) * (205139544993771243769417299038724910102302994022164932376616048896084327472007961091887768951977677 : Int) * (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 : Int) = (64567330840599794626287141415027177861097694624833307246885291463764699268928565007784227602999647728780759486593513975 : Int) * 1277442904657429193368441 * 615145673230750626295880948435828082529682618838013247114796546744262228302956680772498617292384391 := rfl
  have hBridge23 : ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH1) = N3.frac (64567330840599794626287141415027177861097694624833307246885291463764699268928565007784227602999647728780759486593513975) (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 + (64567330840599794626287141415027177861097694624833307246885291463764699268928565007784227602999647728780759486593513975 : Int) * 1) * (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 : Int) = (262002392530620555098428919151046715860791488332500941703552139485946697074712202793280746501723059149048694851069880315452 : Int) * 1 * 261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH1)) = N3.frac (262002392530620555098428919151046715860791488332500941703552139485946697074712202793280746501723059149048694851069880315452) (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (262002392530620555098428919151046715860791488332500941703552139485946697074712202793280746501723059149048694851069880315452 : Int) * 261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 = (262002392530620555098428919151046715860791488332500941703552139485946697074712202793280746501723059149048694851069880315452 : Int) * 261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F00LogY ^ 2) * q11EdgeS000G000082F00LogH1)) = q11EdgeS000G000082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 0 5 q11EdgeS000G000082F00LogH1 q11EdgeS000G000082F00LogH0 q11EdgeS000G000082F00LogH1_exact hBridge32
theorem q11EdgeS000G000082F00LogP0_exact : (q11EdgeS000G000082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F00LogP0 := by
  have hBridge1 : q11EdgeS000G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082F00LogP1_exact : (q11EdgeS000G000082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F00LogP1 := by
  have hBridge1 : q11EdgeS000G000082F00LogP1 = N3.frac (944245013937614300025) (1277442904657429193368441) := rfl
  have hBridge2 : q11EdgeS000G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt4 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge8 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge10 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (944245013937614300025 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1 * 1277442904657429193368441 := rfl
  have hBridge15 : (q11EdgeS000G000082F00LogP0 * (q11EdgeS000G000082F00LogY ^ 2)) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (944245013937614300025 : Int) * 1277442904657429193368441 = (944245013937614300025 : Int) * 1277442904657429193368441 := rfl
  have hBridge19 : (q11EdgeS000G000082F00LogP0 * (q11EdgeS000G000082F00LogY ^ 2)) = q11EdgeS000G000082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 0 q11EdgeS000G000082F00LogP0 q11EdgeS000G000082F00LogP1 q11EdgeS000G000082F00LogP0_exact hBridge19
theorem q11EdgeS000G000082F00LogP2_exact : (q11EdgeS000G000082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F00LogP2 := by
  have hBridge1 : q11EdgeS000G000082F00LogP2 = N3.frac (891598646346045423711304626261370715000625) (1631860374659609732334130770278406987731974770481) := rfl
  have hBridge2 : q11EdgeS000G000082F00LogP1 = N3.frac (944245013937614300025) (1277442904657429193368441) := rfl
  have hBridge3 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt4 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge8 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge10 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge9.trans hBridge8
  have hInt11 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1631860374659609732334130770278406987731974770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (944245013937614300025 : Int) * (944245013937614300025 : Int) * (1631860374659609732334130770278406987731974770481 : Int) = (891598646346045423711304626261370715000625 : Int) * 1277442904657429193368441 * 1277442904657429193368441 := rfl
  have hBridge15 : (q11EdgeS000G000082F00LogP1 * (q11EdgeS000G000082F00LogY ^ 2)) = N3.frac (891598646346045423711304626261370715000625) (1631860374659609732334130770278406987731974770481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1631860374659609732334130770278406987731974770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1631860374659609732334130770278406987731974770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (891598646346045423711304626261370715000625 : Int) * 1631860374659609732334130770278406987731974770481 = (891598646346045423711304626261370715000625 : Int) * 1631860374659609732334130770278406987731974770481 := rfl
  have hBridge19 : (q11EdgeS000G000082F00LogP1 * (q11EdgeS000G000082F00LogY ^ 2)) = q11EdgeS000G000082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 1 q11EdgeS000G000082F00LogP1 q11EdgeS000G000082F00LogP2 q11EdgeS000G000082F00LogP1_exact hBridge19
theorem q11EdgeS000G000082F00LogP3_exact : (q11EdgeS000G000082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F00LogP3 := by
  have hBridge1 : q11EdgeS000G000082F00LogP3 = N3.frac (841887576245779704307856248951057557015183783775469776812515625) (2084608457000532517781963853823539978953747190860321739444640568243790121) := rfl
  have hBridge2 : q11EdgeS000G000082F00LogP2 = N3.frac (891598646346045423711304626261370715000625) (1631860374659609732334130770278406987731974770481) := rfl
  have hBridge3 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt4 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge8 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge10 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge9.trans hBridge8
  have hInt11 : (1631860374659609732334130770278406987731974770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2084608457000532517781963853823539978953747190860321739444640568243790121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (891598646346045423711304626261370715000625 : Int) * (944245013937614300025 : Int) * (2084608457000532517781963853823539978953747190860321739444640568243790121 : Int) = (841887576245779704307856248951057557015183783775469776812515625 : Int) * 1631860374659609732334130770278406987731974770481 * 1277442904657429193368441 := rfl
  have hBridge15 : (q11EdgeS000G000082F00LogP2 * (q11EdgeS000G000082F00LogY ^ 2)) = N3.frac (841887576245779704307856248951057557015183783775469776812515625) (2084608457000532517781963853823539978953747190860321739444640568243790121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2084608457000532517781963853823539978953747190860321739444640568243790121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2084608457000532517781963853823539978953747190860321739444640568243790121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (841887576245779704307856248951057557015183783775469776812515625 : Int) * 2084608457000532517781963853823539978953747190860321739444640568243790121 = (841887576245779704307856248951057557015183783775469776812515625 : Int) * 2084608457000532517781963853823539978953747190860321739444640568243790121 := rfl
  have hBridge19 : (q11EdgeS000G000082F00LogP2 * (q11EdgeS000G000082F00LogY ^ 2)) = q11EdgeS000G000082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 2 q11EdgeS000G000082F00LogP2 q11EdgeS000G000082F00LogP3 q11EdgeS000G000082F00LogP2_exact hBridge19
theorem q11EdgeS000G000082F00LogP4_exact : (q11EdgeS000G000082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F00LogP4 := by
  have hBridge1 : q11EdgeS000G000082F00LogP4 = N3.frac (794948146166100578590738434607884693256118424912735720208808961442437938393750390625) (2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361) := rfl
  have hBridge2 : q11EdgeS000G000082F00LogP3 = N3.frac (841887576245779704307856248951057557015183783775469776812515625) (2084608457000532517781963853823539978953747190860321739444640568243790121) := rfl
  have hBridge3 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt4 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge8 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge10 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge9.trans hBridge8
  have hInt11 : (2084608457000532517781963853823539978953747190860321739444640568243790121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (841887576245779704307856248951057557015183783775469776812515625 : Int) * (944245013937614300025 : Int) * (2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361 : Int) = (794948146166100578590738434607884693256118424912735720208808961442437938393750390625 : Int) * 2084608457000532517781963853823539978953747190860321739444640568243790121 * 1277442904657429193368441 := rfl
  have hBridge15 : (q11EdgeS000G000082F00LogP3 * (q11EdgeS000G000082F00LogY ^ 2)) = N3.frac (794948146166100578590738434607884693256118424912735720208808961442437938393750390625) (2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (794948146166100578590738434607884693256118424912735720208808961442437938393750390625 : Int) * 2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361 = (794948146166100578590738434607884693256118424912735720208808961442437938393750390625 : Int) * 2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361 := rfl
  have hBridge19 : (q11EdgeS000G000082F00LogP3 * (q11EdgeS000G000082F00LogY ^ 2)) = q11EdgeS000G000082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 3 q11EdgeS000G000082F00LogP3 q11EdgeS000G000082F00LogP4 q11EdgeS000G000082F00LogP3_exact hBridge19
theorem q11EdgeS000G000082F00LogP5_exact : (q11EdgeS000G000082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F00LogP5 := by
  have hBridge1 : q11EdgeS000G000082F00LogP5 = N3.frac (750625823356290290614419116245024450398860596474512979017191404523127971112098698651018548465429697265625) (3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201) := rfl
  have hBridge2 : q11EdgeS000G000082F00LogP4 = N3.frac (794948146166100578590738434607884693256118424912735720208808961442437938393750390625) (2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361) := rfl
  have hBridge3 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt4 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge8 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge10 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge9.trans hBridge8
  have hInt11 : (2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (794948146166100578590738434607884693256118424912735720208808961442437938393750390625 : Int) * (944245013937614300025 : Int) * (3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201 : Int) = (750625823356290290614419116245024450398860596474512979017191404523127971112098698651018548465429697265625 : Int) * 2662968282384201845436714062492762262033258090207849554609508860364771551095050566114712628971361 * 1277442904657429193368441 := rfl
  have hBridge15 : (q11EdgeS000G000082F00LogP4 * (q11EdgeS000G000082F00LogY ^ 2)) = N3.frac (750625823356290290614419116245024450398860596474512979017191404523127971112098698651018548465429697265625) (3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (750625823356290290614419116245024450398860596474512979017191404523127971112098698651018548465429697265625 : Int) * 3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201 = (750625823356290290614419116245024450398860596474512979017191404523127971112098698651018548465429697265625 : Int) * 3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201 := rfl
  have hBridge19 : (q11EdgeS000G000082F00LogP4 * (q11EdgeS000G000082F00LogY ^ 2)) = q11EdgeS000G000082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 4 q11EdgeS000G000082F00LogP4 q11EdgeS000G000082F00LogP5 q11EdgeS000G000082F00LogP4_exact hBridge19
theorem q11EdgeS000G000082F00LogP6_exact : (q11EdgeS000G000082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F00LogP6 := by
  have hBridge1 : q11EdgeS000G000082F00LogP6 = N3.frac (708774691036993535039883373421374030202247685553002272261761094561410661076806511722782933903368962617871546090681640869140625) (4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641) := rfl
  have hBridge2 : q11EdgeS000G000082F00LogP5 = N3.frac (750625823356290290614419116245024450398860596474512979017191404523127971112098698651018548465429697265625) (3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201) := rfl
  have hBridge3 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hInt4 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge8 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge10 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge9.trans hBridge8
  have hInt11 : (3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (750625823356290290614419116245024450398860596474512979017191404523127971112098698651018548465429697265625 : Int) * (944245013937614300025 : Int) * (4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641 : Int) = (708774691036993535039883373421374030202247685553002272261761094561410661076806511722782933903368962617871546090681640869140625 : Int) * 3401789937659479939010423792332879073804290787504884524627340963564713407473289275691856652910650123393765118072510218201 * 1277442904657429193368441 := rfl
  have hBridge15 : (q11EdgeS000G000082F00LogP5 * (q11EdgeS000G000082F00LogY ^ 2)) = N3.frac (708774691036993535039883373421374030202247685553002272261761094561410661076806511722782933903368962617871546090681640869140625) (4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (708774691036993535039883373421374030202247685553002272261761094561410661076806511722782933903368962617871546090681640869140625 : Int) * 4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641 = (708774691036993535039883373421374030202247685553002272261761094561410661076806511722782933903368962617871546090681640869140625 : Int) * 4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641 := rfl
  have hBridge19 : (q11EdgeS000G000082F00LogP5 * (q11EdgeS000G000082F00LogY ^ 2)) = q11EdgeS000G000082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00LogY ^ 2) 5 q11EdgeS000G000082F00LogP5 q11EdgeS000G000082F00LogP6 q11EdgeS000G000082F00LogP5_exact hBridge19
def q11EdgeS000G000082F00LogPositive : QI := ⟨((1173085578319 : Rat) / 549755813888), ((73317848645 : Rat) / 34359738368)⟩
theorem q11EdgeS000G000082F00LogPositive_exact : logPos q11EdgeS000G000082F00LogArgument q11EdgeS000G000082F00LogK = q11EdgeS000G000082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082F00LogArgument q11EdgeS000G000082F00LogK q11EdgeS000G000082F00LogDown q11EdgeS000G000082F00LogUp q11EdgeS000G000082F00LogY q11EdgeS000G000082F00LogH0 q11EdgeS000G000082F00LogP6 q11EdgeS000G000082F00LogPositive
    q11EdgeS000G000082F00LogDown_exact q11EdgeS000G000082F00LogUp_exact q11EdgeS000G000082F00LogY_exact q11EdgeS000G000082F00LogH0_exact q11EdgeS000G000082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F00LogDown = N3.frac (580484383883) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G000082F00LogUp = N3.frac (1160968767767) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082F00LogY = N3.frac (30728569995) (1130240197771) := rfl
  have hBridge7 : q11EdgeS000G000082F00LogH0 = N3.frac (262002392530620555098428919151046715860791488332500941703552139485946697074712202793280746501723059149048694851069880315452) (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477) := rfl
  have hBridge8 : q11EdgeS000G000082F00LogP6 = N3.frac (708774691036993535039883373421374030202247685553002272261761094561410661076806511722782933903368962617871546090681640869140625) (4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (580484383883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580484383882 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1130240197771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130240197770 rfl
  have hInt15 : (0 : Int) * 1130240197771 ≤ (30728569995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30728569995 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G000082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30728569995 : Int) * (262002392530620555098428919151046715860791488332500941703552139485946697074712202793280746501723059149048694851069880315452 : Int) * (296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 : Int) = (8050958857734638908127827156665134985843207925325481020541016458325916399899355668013961934564048411167067957394496917909639462062740 : Int) * 1130240197771 * 261937825199779955303802632009631688682930390637876108396305254194482932375443274228272962274120059501319914091583286801477 := rfl
  have hBridge21 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0) = N3.frac (8050958857734638908127827156665134985843207925325481020541016458325916399899355668013961934564048411167067957394496917909639462062740) (296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8050958857734638908127827156665134985843207925325481020541016458325916399899355668013961934564048411167067957394496917909639462062740 : Int) * (296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 : Int) = (16101917715469277816255654313330269971686415850650962041082032916651832799798711336027923869128096822334135914788993835819278924125480 : Int) * 1 * 296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) = N3.frac (16101917715469277816255654313330269971686415850650962041082032916651832799798711336027923869128096822334135914788993835819278924125480) (296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4911563235080617216721058141226623399873872064265637200644659332955140384072748146888454848643426831973344805439869649775428158792461654523239875175121345211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30728569995 : Int) * (708774691036993535039883373421374030202247685553002272261761094561410661076806511722782933903368962617871546090681640869140625 : Int) * (4911563235080617216721058141226623399873872064265637200644659332955140384072748146888454848643426831973344805439869649775428158792461654523239875175121345211 : Int) = (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875 : Int) * 1130240197771 * 4345592418998141031143569747072914559311727380579347232522807376917294241720828025480053281982418956176002816707616600627641417807891079097194641 := rfl
  have hBridge31 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) = N3.frac (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875) (4911563235080617216721058141226623399873872064265637200644659332955140384072748146888454848643426831973344805439869649775428158792461654523239875175121345211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1130240197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30728569995 : Int) * (30728569995 : Int) * (1277442904657429193368441 : Int) = (944245013937614300025 : Int) * 1130240197771 * 1130240197771 := rfl
  have hBridge36 : (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) = N3.frac (944245013937614300025) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G000082F00LogY ^ 2) = (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogY) := pow_two q11EdgeS000G000082F00LogY
  have hBridge38 : (q11EdgeS000G000082F00LogY ^ 2) = N3.frac (944245013937614300025) (1277442904657429193368441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1277442904657429193368441 - (944245013937614300025 : Int) * 1) * (1277442904657429193368441 : Int) = (1276498659643491579068416 : Int) * 1 * 1277442904657429193368441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2)) = N3.frac (1276498659643491579068416) (1277442904657429193368441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4911563235080617216721058141226623399873872064265637200644659332955140384072748146888454848643426831973344805439869649775428158792461654523239875175121345211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1277442904657429193368441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4907932764334366632099794948627228300409405656970100446465705187832983298497449314541667580004381002005463057027178443695661130735415362888713388681840295936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1276498659643491579068416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875 : Int) * 1277442904657429193368441 * (4907932764334366632099794948627228300409405656970100446465705187832983298497449314541667580004381002005463057027178443695661130735415362888713388681840295936 : Int) = (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875 : Int) * 4911563235080617216721058141226623399873872064265637200644659332955140384072748146888454848643426831973344805439869649775428158792461654523239875175121345211 * (1276498659643491579068416 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))) = N3.frac (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875) (4907932764334366632099794948627228300409405656970100446465705187832983298497449314541667580004381002005463057027178443695661130735415362888713388681840295936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4907932764334366632099794948627228300409405656970100446465705187832983298497449314541667580004381002005463057027178443695661130735415362888713388681840295936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2453966382167183316049897474313614150204702828485050223232852593916491649248724657270833790002190501002731528513589221847830565367707681444356694340920147968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875 : Int) * (2453966382167183316049897474313614150204702828485050223232852593916491649248724657270833790002190501002731528513589221847830565367707681444356694340920147968 : Int) = (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875 : Int) * 1 * 4907932764334366632099794948627228300409405656970100446465705187832983298497449314541667580004381002005463057027178443695661130735415362888713388681840295936 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2)))) = N3.frac (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875) (2453966382167183316049897474313614150204702828485050223232852593916491649248724657270833790002190501002731528513589221847830565367707681444356694340920147968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G000082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G000082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G000082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G000082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160968767767 : Int) * 549755813888 - (580484383883 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G000082F00LogUp - q11EdgeS000G000082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160968767766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (580484383883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1160968767766 : Int) = (1 : Int) * 1099511627776 * (580484383883 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G000082F00LogUp - q11EdgeS000G000082F00LogDown) / q11EdgeS000G000082F00LogDown) = N3.frac (1) (1160968767766) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2453966382167183316049897474313614150204702828485050223232852593916491649248724657270833790002190501002731528513589221847830565367707681444356694340920147968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16101917715469277816255654313330269971686415850650962041082032916651832799798711336027923869128096822334135914788993835819278924125480 : Int) * 2453966382167183316049897474313614150204702828485050223232852593916491649248724657270833790002190501002731528513589221847830565367707681444356694340920147968 - (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875 : Int) * 296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767) * (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 : Int) = (10277038190743162570775877403039076074763503725500152132991849822899651987321703965762673977043955958743210377636049034967020598854566946524248347630532310465 : Int) * 296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 * 2453966382167183316049897474313614150204702828485050223232852593916491649248724657270833790002190501002731528513589221847830565367707681444356694340920147968 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))))) = N3.frac (10277038190743162570775877403039076074763503725500152132991849822899651987321703965762673977043955958743210377636049034967020598854566946524248347630532310465) (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G000082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10277038190743162570775877403039076074763503725500152132991849822899651987321703965762673977043955958743210377636049034967020598854566946524248347630532310465 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536) * (90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 : Int) = (192260155790800037318061835581511557759440459378117021145456786022458466137232566681227871916734864774628234643965973982234689004755866743122563706283636452635530229767610293 : Int) * 188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))))) + ((q11EdgeS000G000082F00LogK : Rat) * L2.lo)) = N3.frac (192260155790800037318061835581511557759440459378117021145456786022458466137232566681227871916734864774628234643965973982234689004755866743122563706283636452635530229767610293) (90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2453966382167183316049897474313614150204702828485050223232852593916491649248724657270833790002190501002731528513589221847830565367707681444356694340920147968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16101917715469277816255654313330269971686415850650962041082032916651832799798711336027923869128096822334135914788993835819278924125480 : Int) * 2453966382167183316049897474313614150204702828485050223232852593916491649248724657270833790002190501002731528513589221847830565367707681444356694340920147968 + (21779632704214754975835541356815414516145012011842180605589572756198121324837870966545323420641131734113804241966379418708840330810546875 : Int) * 296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767) * (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 : Int) = (10277038190743162574129940839488148341042177094449725968478181672723347800582498170217184661068988087591190184414783322020546452117389377005409758575356529215 : Int) * 296052659357504924268251427190916454993863947226379379597235884146458816785105025087555020280473477965770107338411823881019578494907767 * 2453966382167183316049897474313614150204702828485050223232852593916491649248724657270833790002190501002731528513589221847830565367707681444356694340920147968 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))))) = N3.frac (10277038190743162574129940839488148341042177094449725968478181672723347800582498170217184661068988087591190184414783322020546452117389377005409758575356529215) (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160968767766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10277038190743162574129940839488148341042177094449725968478181672723347800582498170217184661068988087591190184414783322020546452117389377005409758575356529215 : Int) * 1160968767766 + (1 : Int) * 188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536) * (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 : Int) = (10277038190905919244828732778290208707236136943725489364831560148737286715706553913231953549731555556225462227327853301985076165800421810256140480085934197311 : Int) * 188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 * 1160968767766 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))))) + ((q11EdgeS000G000082F00LogUp - q11EdgeS000G000082F00LogDown) / q11EdgeS000G000082F00LogDown)) = N3.frac (10277038190905919244828732778290208707236136943725489364831560148737286715706553913231953549731555556225462227327853301985076165800421810256140480085934197311) (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G000082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10277038190905919244828732778290208707236136943725489364831560148737286715706553913231953549731555556225462227327853301985076165800421810256140480085934197311 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536) * (90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 : Int) = (192260155790877645748266094314083995035555952930702519049536698532003640416422457970301810831827359259201510427114887495775761158816466057802062852294675405109955734639337547 : Int) * 188955411426873115335842105522148289565762117793348867188929649731569856992151798609854201830168668577210327695546370082282953533313491471215465464250851393536 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))))) + ((q11EdgeS000G000082F00LogUp - q11EdgeS000G000082F00LogDown) / q11EdgeS000G000082F00LogDown)) + ((q11EdgeS000G000082F00LogK : Rat) * L2.hi)) = N3.frac (192260155790877645748266094314083995035555952930702519049536698532003640416422457970301810831827359259201510427114887495775761158816466057802062852294675405109955734639337547) (90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346171156638 : Int) * 90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 ≤ (192260155790800037318061835581511557759440459378117021145456786022458466137232566681227871916734864774628234643965973982234689004755866743122563706283636452635530229767610293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74341824867577405424161091344573618357184347755368589689989558689795418169664525954487138343679085167603357006050801207288940720679006500014443409968984184640483458042298368 rfl
  have hInt114 : (192260155790800037318061835581511557759440459378117021145456786022458466137232566681227871916734864774628234643965973982234689004755866743122563706283636452635530229767610293 : Int) * 1099511627776 < ((2346171156638 : Int)+1) * 90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15759136544315063665271675341936605778101085915318545619673093197893150418664693200754924144003576164150530025288066973120945416955982032631480902742183815359516541957701631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))))) + ((q11EdgeS000G000082F00LogK : Rat) * L2.lo))) = N3.frac (2346171156638) 1099511627776 := root129_rdn_cert (2346171156638 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346171156640 : Int)-1) * 90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 < (192260155790877645748266094314083995035555952930702519049536698532003640416422457970301810831827359259201510427114887495775761158816466057802062852294675405109955734639337547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69572234878709539552911505951469276398812768011022369334006615919791703435504846952585140189461000914472558254099594970315255212410175734367854997355306056603934584284905471 rfl
  have hInt118 : (192260155790877645748266094314083995035555952930702519049536698532003640416422457970301810831827359259201510427114887495775761158816466057802062852294675405109955734639337547 : Int) * 1099511627776 ≤ (2346171156640 : Int) * 90100961411892469089432766686510224135285433670687135309662651887688568588329219155242062487682661331753887031338868180409886137634988532645924312711168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20528726533182929536521260735040947736472665659664765975656035967896865152824372202656922298221660417281328777239273210094630925224812798278069315355861943396065415715094528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))))) + ((q11EdgeS000G000082F00LogUp - q11EdgeS000G000082F00LogDown) / q11EdgeS000G000082F00LogDown)) + ((q11EdgeS000G000082F00LogK : Rat) * L2.hi))) = N3.frac (2346171156640) 1099511627776 := root129_rup_cert (2346171156640 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G000082F00LogPositive.lo = N3.frac (1173085578319) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G000082F00LogPositive.hi = N3.frac (73317848645) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346171156638 : Int) * 549755813888 = (1173085578319 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))))) + ((q11EdgeS000G000082F00LogK : Rat) * L2.lo))) = q11EdgeS000G000082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346171156640 : Int) * 34359738368 = (73317848645 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082F00LogY * q11EdgeS000G000082F00LogP6) / ((1 : Rat) - (q11EdgeS000G000082F00LogY ^ 2))))) + ((q11EdgeS000G000082F00LogUp - q11EdgeS000G000082F00LogDown) / q11EdgeS000G000082F00LogDown)) + ((q11EdgeS000G000082F00LogK : Rat) * L2.hi))) = q11EdgeS000G000082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G000082F00LogValue : QI := ⟨((1173085578319 : Rat) / 549755813888), ((73317848645 : Rat) / 34359738368)⟩
theorem q11EdgeS000G000082F00LogValue_exact : logI q11EdgeS000G000082F00LogArgument = q11EdgeS000G000082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082F00LogArgument q11EdgeS000G000082F00LogK q11EdgeS000G000082F00LogPositive q11EdgeS000G000082F00LogValue q11EdgeS000G000082F00LogK_exact q11EdgeS000G000082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F00LogArgument = N3.frac (337886481211130040905314601912973306892201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (337886481211130040905314601912973306892201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337886481211130040905314601912973306892200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F00LogPositive.lo = N3.frac (1173085578319) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G000082F00LogPositive.hi = N3.frac (73317848645) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G000082F00LogValue.lo = N3.frac (1173085578319) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G000082F00LogValue.hi = N3.frac (73317848645) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1173085578319 : Int) * 549755813888 = (1173085578319 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G000082F00LogPositive.lo = q11EdgeS000G000082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (73317848645 : Int) * 34359738368 = (73317848645 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G000082F00LogPositive.hi = q11EdgeS000G000082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082F00AtanMagnitude : Rat := ((83040001469843759307 : Rat) / 25091530000000000)
def q11EdgeS000G000082F00AtanReduced : Rat := ((25091530000000000 : Rat) / 83040001469843759307)
def q11EdgeS000G000082F00AtanRatio : Rat := ((25091530000000000 : Rat) / 83040001469843759307)
def q11EdgeS000G000082F00AtanDown : Rat := ((332230593 : Rat) / 1099511627776)
def q11EdgeS000G000082F00AtanUp : Rat := ((166115297 : Rat) / 549755813888)
def q11EdgeS000G000082F00AtanIndex : Nat := 0
theorem q11EdgeS000G000082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082F00AtanArgument = q11EdgeS000G000082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082F00AtanArgument = N3.frac (83040001469843759307) (25091530000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25091530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25091529999999999 rfl
  have hInt5 : (0 : Int) * 25091530000000000 ≤ (83040001469843759307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83040001469843759307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082F00AtanMagnitude = N3.frac (83040001469843759307) (25091530000000000) := rfl
  have hInt8 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (83040001469843759307 : Int) * 25091530000000000 = (83040001469843759307 : Int) * 25091530000000000 := rfl
  have hBridge11 : q11EdgeS000G000082F00AtanArgument = q11EdgeS000G000082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082F00AtanMagnitude = q11EdgeS000G000082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G000082F00AtanMagnitude = N3.frac (83040001469843759307) (25091530000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25091530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25091529999999999 rfl
  have hInt5 : (1 : Int) * 25091530000000000 < (83040001469843759307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83014909939843759306 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25091530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25091530000000000 * (83040001469843759307 : Int) = (25091530000000000 : Int) * 1 * (83040001469843759307 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082F00AtanMagnitude) = N3.frac (25091530000000000) (83040001469843759307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082F00AtanReduced = N3.frac (25091530000000000) (83040001469843759307) := rfl
  have hInt14 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25091530000000000 : Int) * 83040001469843759307 = (25091530000000000 : Int) * 83040001469843759307 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082F00AtanMagnitude) = q11EdgeS000G000082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082F00AtanIndex_exact : atIdx q11EdgeS000G000082F00AtanReduced = q11EdgeS000G000082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G000082F00AtanReduced = N3.frac (25091530000000000) (83040001469843759307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (83040001469843759307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83040001469843759306 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25091530000000000 : Int) * 8 < (1 : Int) * 83040001469843759307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82839269229843759306 rfl
  have hBridge13 : q11EdgeS000G000082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082F00AtanIndex]
theorem q11EdgeS000G000082F00AtanRatio_exact : (q11EdgeS000G000082F00AtanReduced - (q11EdgeS000G000082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082F00AtanReduced * ((q11EdgeS000G000082F00AtanIndex : Rat) / 4)) = q11EdgeS000G000082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G000082F00AtanReduced = N3.frac (25091530000000000) (83040001469843759307) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25091530000000000 : Int) * 1 - (0 : Int) * 83040001469843759307) * (83040001469843759307 : Int) = (25091530000000000 : Int) * 83040001469843759307 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082F00AtanReduced - ((q11EdgeS000G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (25091530000000000) (83040001469843759307) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25091530000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 83040001469843759307 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082F00AtanReduced * ((q11EdgeS000G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082F00AtanReduced * ((q11EdgeS000G000082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25091530000000000 : Int) * 1 * (83040001469843759307 : Int) = (25091530000000000 : Int) * 83040001469843759307 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F00AtanReduced - ((q11EdgeS000G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F00AtanReduced * ((q11EdgeS000G000082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25091530000000000) (83040001469843759307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082F00AtanRatio = N3.frac (25091530000000000) (83040001469843759307) := rfl
  have hInt35 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (83040001469843759307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25091530000000000 : Int) * 83040001469843759307 = (25091530000000000 : Int) * 83040001469843759307 := rfl
  have hBridge38 : ((q11EdgeS000G000082F00AtanReduced - ((q11EdgeS000G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F00AtanReduced * ((q11EdgeS000G000082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082F00AtanDown_exact : rdn q11EdgeS000G000082F00AtanRatio = q11EdgeS000G000082F00AtanDown := by
  have hBridge1 : q11EdgeS000G000082F00AtanRatio = N3.frac (25091530000000000) (83040001469843759307) := rfl
  have hInt2 : 0 < (83040001469843759307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (332230593 : Int) * 83040001469843759307 ≤ (25091530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62643273508086120949 rfl
  have hInt4 : (25091530000000000 : Int) * 1099511627776 < ((332230593 : Int)+1) * 83040001469843759307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20396727961757638357 rfl
  have hBridge5 : (rdn q11EdgeS000G000082F00AtanRatio) = N3.frac (332230593) 1099511627776 := root129_rdn_cert (332230593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (332230593 : Int) * 1099511627776 = (332230593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082F00AtanRatio) = q11EdgeS000G000082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082F00AtanUp_exact : rup q11EdgeS000G000082F00AtanRatio = q11EdgeS000G000082F00AtanUp := by
  have hBridge1 : q11EdgeS000G000082F00AtanRatio = N3.frac (25091530000000000) (83040001469843759307) := rfl
  have hInt2 : 0 < (83040001469843759307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((332230594 : Int)-1) * 83040001469843759307 < (25091530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643273508086120948 rfl
  have hInt4 : (25091530000000000 : Int) * 1099511627776 ≤ (332230594 : Int) * 83040001469843759307 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20396727961757638358 rfl
  have hBridge5 : (rup q11EdgeS000G000082F00AtanRatio) = N3.frac (332230594) 1099511627776 := root129_rup_cert (332230594 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F00AtanUp = N3.frac (166115297) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (332230594 : Int) * 549755813888 = (166115297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082F00AtanRatio) = q11EdgeS000G000082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082F00AtanH0 : Rat := ((994166172807056104064472792715602089268072183147285097947221091036856316519612312314142191423992570245885632523410744985437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G000082F00AtanH1 : Rat := ((822354963780031864202424989285493101940851903072165548531597551071788195897779100064221319148760681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G000082F00AtanH2 : Rat := ((136047215115533663253369011305536553439754988899928053226269519098398475357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G000082F00AtanH3 : Rat := ((16076516869005446453037288232026221199130862737671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G000082F00AtanH4 : Rat := ((13298183022366418595583095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G000082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F00AtanP1 : Rat := ((110377166925131649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G000082F00AtanP2 : Rat := ((12183118978418376042922035981459201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G000082F00AtanP3 : Rat := ((1344738157149624460407416331074053076969050047352449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G000082F00AtanP4 : Rat := ((148428388042298014701103036793519996965492278148830316050233227558401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G000082F00AtanP5 : Rat := ((16383104963372942378117134365120158977076464764112483881103115005672834517261760933249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G000082F00AtanP6 : Rat := ((1808320711294168091283164491512658427717339903566497522330621022509086121437085003440031649154426297601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G000082F00AtanH6_exact : hsum (-q11EdgeS000G000082F00AtanDown ^ 2) 6 0 = q11EdgeS000G000082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge8 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (-110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082F00AtanH5_exact : hsum (-q11EdgeS000G000082F00AtanDown ^ 2) 5 1 = q11EdgeS000G000082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge8 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (-110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-110377166925131649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH6)) = q11EdgeS000G000082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F00AtanDown ^ 2) 5 0 q11EdgeS000G000082F00AtanH6 q11EdgeS000G000082F00AtanH5 q11EdgeS000G000082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_59211b0be9efaba5 : q11EdgeS000G000082F00AtanH4 = N3.frac (13298183022366418595583095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanH4_exact : hsum (-q11EdgeS000G000082F00AtanDown ^ 2) 4 2 = q11EdgeS000G000082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge8 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (-110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F00AtanH4 = N3.frac (13298183022366418595583095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59211b0be9efaba5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-110377166925131649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-110377166925131649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH5) = N3.frac (-110377166925131649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-110377166925131649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298183022366418595583095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH5)) = N3.frac (13298183022366418595583095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298183022366418595583095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298183022366418595583095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH5)) = q11EdgeS000G000082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F00AtanDown ^ 2) 4 1 q11EdgeS000G000082F00AtanH5 q11EdgeS000G000082F00AtanH4 q11EdgeS000G000082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0f4fe96196ff4f7 : q11EdgeS000G000082F00AtanH3 = N3.frac (16076516869005446453037288232026221199130862737671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanH3_exact : hsum (-q11EdgeS000G000082F00AtanDown ^ 2) 3 3 = q11EdgeS000G000082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge8 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (-110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F00AtanH3 = N3.frac (16076516869005446453037288232026221199130862737671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0f4fe96196ff4f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F00AtanH4 = N3.frac (13298183022366418595583095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59211b0be9efaba5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-110377166925131649 : Int) * (13298183022366418595583095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-163090640806743320703978984573869199319295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH4) = N3.frac (-163090640806743320703978984573869199319295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-163090640806743320703978984573869199319295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076516869005446453037288232026221199130862737671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH4)) = N3.frac (16076516869005446453037288232026221199130862737671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076516869005446453037288232026221199130862737671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076516869005446453037288232026221199130862737671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH4)) = q11EdgeS000G000082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F00AtanDown ^ 2) 3 2 q11EdgeS000G000082F00AtanH4 q11EdgeS000G000082F00AtanH3 q11EdgeS000G000082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b4f1101e06a592b9 : q11EdgeS000G000082F00AtanH2 = N3.frac (136047215115533663253369011305536553439754988899928053226269519098398475357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanH2_exact : hsum (-q11EdgeS000G000082F00AtanDown ^ 2) 2 4 = q11EdgeS000G000082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge8 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (-110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F00AtanH2 = N3.frac (136047215115533663253369011305536553439754988899928053226269519098398475357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4f1101e06a592b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F00AtanH3 = N3.frac (16076516869005446453037288232026221199130862737671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0f4fe96196ff4f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-110377166925131649 : Int) * (16076516869005446453037288232026221199130862737671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1774480386024908979250333634455792254231898921309818831680226649479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH3) = N3.frac (-1774480386024908979250333634455792254231898921309818831680226649479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1774480386024908979250333634455792254231898921309818831680226649479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047215115533663253369011305536553439754988899928053226269519098398475357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH3)) = N3.frac (136047215115533663253369011305536553439754988899928053226269519098398475357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047215115533663253369011305536553439754988899928053226269519098398475357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047215115533663253369011305536553439754988899928053226269519098398475357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH3)) = q11EdgeS000G000082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F00AtanDown ^ 2) 2 3 q11EdgeS000G000082F00AtanH3 q11EdgeS000G000082F00AtanH2 q11EdgeS000G000082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d85dd119495784d9 : q11EdgeS000G000082F00AtanH1 = N3.frac (822354963780031864202424989285493101940851903072165548531597551071788195897779100064221319148760681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanH1_exact : hsum (-q11EdgeS000G000082F00AtanDown ^ 2) 1 5 = q11EdgeS000G000082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge8 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (-110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F00AtanH1 = N3.frac (822354963780031864202424989285493101940851903072165548531597551071788195897779100064221319148760681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d85dd119495784d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F00AtanH2 = N3.frac (136047215115533663253369011305536553439754988899928053226269519098398475357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4f1101e06a592b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-110377166925131649 : Int) * (136047215115533663253369011305536553439754988899928053226269519098398475357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-15016506172506552789196594820727063112678381922632671155979922132842589170564873028107273693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH2) = N3.frac (-15016506172506552789196594820727063112678381922632671155979922132842589170564873028107273693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-15016506172506552789196594820727063112678381922632671155979922132842589170564873028107273693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354963780031864202424989285493101940851903072165548531597551071788195897779100064221319148760681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH2)) = N3.frac (822354963780031864202424989285493101940851903072165548531597551071788195897779100064221319148760681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354963780031864202424989285493101940851903072165548531597551071788195897779100064221319148760681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354963780031864202424989285493101940851903072165548531597551071788195897779100064221319148760681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH2)) = q11EdgeS000G000082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F00AtanDown ^ 2) 1 4 q11EdgeS000G000082F00AtanH2 q11EdgeS000G000082F00AtanH1 q11EdgeS000G000082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4eb797676d28bf9 : q11EdgeS000G000082F00AtanH0 = N3.frac (994166172807056104064472792715602089268072183147285097947221091036856316519612312314142191423992570245885632523410744985437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanH0_exact : hsum (-q11EdgeS000G000082F00AtanDown ^ 2) 0 6 = q11EdgeS000G000082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge8 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (-110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F00AtanH0 = N3.frac (994166172807056104064472792715602089268072183147285097947221091036856316519612312314142191423992570245885632523410744985437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4eb797676d28bf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F00AtanH1 = N3.frac (822354963780031864202424989285493101940851903072165548531597551071788195897779100064221319148760681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d85dd119495784d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-110377166925131649 : Int) * (822354963780031864202424989285493101940851903072165548531597551071788195897779100064221319148760681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-30256403702953056088505557482348864547091965954492582761231293017956871547618271269588860494856937088686097039964323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH1) = N3.frac (-30256403702953056088505557482348864547091965954492582761231293017956871547618271269588860494856937088686097039964323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-30256403702953056088505557482348864547091965954492582761231293017956871547618271269588860494856937088686097039964323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994166172807056104064472792715602089268072183147285097947221091036856316519612312314142191423992570245885632523410744985437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH1)) = N3.frac (994166172807056104064472792715602089268072183147285097947221091036856316519612312314142191423992570245885632523410744985437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994166172807056104064472792715602089268072183147285097947221091036856316519612312314142191423992570245885632523410744985437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994166172807056104064472792715602089268072183147285097947221091036856316519612312314142191423992570245885632523410744985437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F00AtanDown ^ 2)) * q11EdgeS000G000082F00AtanH1)) = q11EdgeS000G000082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F00AtanDown ^ 2) 0 5 q11EdgeS000G000082F00AtanH1 q11EdgeS000G000082F00AtanH0 q11EdgeS000G000082F00AtanH1_exact hBridge33
theorem q11EdgeS000G000082F00AtanP0_exact : (q11EdgeS000G000082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d6e1748b55af0fe : q11EdgeS000G000082F00AtanP1 = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanP1_exact : (q11EdgeS000G000082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G000082F00AtanP1 = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d6e1748b55af0fe
  have hBridge2 : q11EdgeS000G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge10 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (110377166925131649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F00AtanP0 * (q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110377166925131649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (110377166925131649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F00AtanP0 * (q11EdgeS000G000082F00AtanDown ^ 2)) = q11EdgeS000G000082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00AtanDown ^ 2) 0 q11EdgeS000G000082F00AtanP0 q11EdgeS000G000082F00AtanP1 q11EdgeS000G000082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a3083e79bd193b5 : q11EdgeS000G000082F00AtanP2 = N3.frac (12183118978418376042922035981459201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanP2_exact : (q11EdgeS000G000082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G000082F00AtanP2 = N3.frac (12183118978418376042922035981459201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a3083e79bd193b5
  have hBridge2 : q11EdgeS000G000082F00AtanP1 = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d6e1748b55af0fe
  have hBridge3 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge10 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110377166925131649 : Int) * (110377166925131649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12183118978418376042922035981459201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F00AtanP1 * (q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (12183118978418376042922035981459201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12183118978418376042922035981459201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12183118978418376042922035981459201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F00AtanP1 * (q11EdgeS000G000082F00AtanDown ^ 2)) = q11EdgeS000G000082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00AtanDown ^ 2) 1 q11EdgeS000G000082F00AtanP1 q11EdgeS000G000082F00AtanP2 q11EdgeS000G000082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f67db5d33cc5bc33 : q11EdgeS000G000082F00AtanP3 = N3.frac (1344738157149624460407416331074053076969050047352449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanP3_exact : (q11EdgeS000G000082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G000082F00AtanP3 = N3.frac (1344738157149624460407416331074053076969050047352449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f67db5d33cc5bc33
  have hBridge2 : q11EdgeS000G000082F00AtanP2 = N3.frac (12183118978418376042922035981459201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a3083e79bd193b5
  have hBridge3 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge10 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12183118978418376042922035981459201 : Int) * (110377166925131649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1344738157149624460407416331074053076969050047352449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F00AtanP2 * (q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (1344738157149624460407416331074053076969050047352449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1344738157149624460407416331074053076969050047352449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1344738157149624460407416331074053076969050047352449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F00AtanP2 * (q11EdgeS000G000082F00AtanDown ^ 2)) = q11EdgeS000G000082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00AtanDown ^ 2) 2 q11EdgeS000G000082F00AtanP2 q11EdgeS000G000082F00AtanP3 q11EdgeS000G000082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e9fc2c94b96cdb09 : q11EdgeS000G000082F00AtanP4 = N3.frac (148428388042298014701103036793519996965492278148830316050233227558401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanP4_exact : (q11EdgeS000G000082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G000082F00AtanP4 = N3.frac (148428388042298014701103036793519996965492278148830316050233227558401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9fc2c94b96cdb09
  have hBridge2 : q11EdgeS000G000082F00AtanP3 = N3.frac (1344738157149624460407416331074053076969050047352449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f67db5d33cc5bc33
  have hBridge3 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge10 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1344738157149624460407416331074053076969050047352449 : Int) * (110377166925131649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (148428388042298014701103036793519996965492278148830316050233227558401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F00AtanP3 * (q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (148428388042298014701103036793519996965492278148830316050233227558401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148428388042298014701103036793519996965492278148830316050233227558401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (148428388042298014701103036793519996965492278148830316050233227558401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F00AtanP3 * (q11EdgeS000G000082F00AtanDown ^ 2)) = q11EdgeS000G000082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00AtanDown ^ 2) 3 q11EdgeS000G000082F00AtanP3 q11EdgeS000G000082F00AtanP4 q11EdgeS000G000082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_46d1cad79c3a7bae : q11EdgeS000G000082F00AtanP5 = N3.frac (16383104963372942378117134365120158977076464764112483881103115005672834517261760933249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanP5_exact : (q11EdgeS000G000082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G000082F00AtanP5 = N3.frac (16383104963372942378117134365120158977076464764112483881103115005672834517261760933249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46d1cad79c3a7bae
  have hBridge2 : q11EdgeS000G000082F00AtanP4 = N3.frac (148428388042298014701103036793519996965492278148830316050233227558401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9fc2c94b96cdb09
  have hBridge3 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge10 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148428388042298014701103036793519996965492278148830316050233227558401 : Int) * (110377166925131649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16383104963372942378117134365120158977076464764112483881103115005672834517261760933249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F00AtanP4 * (q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (16383104963372942378117134365120158977076464764112483881103115005672834517261760933249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16383104963372942378117134365120158977076464764112483881103115005672834517261760933249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16383104963372942378117134365120158977076464764112483881103115005672834517261760933249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F00AtanP4 * (q11EdgeS000G000082F00AtanDown ^ 2)) = q11EdgeS000G000082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00AtanDown ^ 2) 4 q11EdgeS000G000082F00AtanP4 q11EdgeS000G000082F00AtanP5 q11EdgeS000G000082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2499ee8ad6b294aa : q11EdgeS000G000082F00AtanP6 = N3.frac (1808320711294168091283164491512658427717339903566497522330621022509086121437085003440031649154426297601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanP6_exact : (q11EdgeS000G000082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G000082F00AtanP6 = N3.frac (1808320711294168091283164491512658427717339903566497522330621022509086121437085003440031649154426297601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2499ee8ad6b294aa
  have hBridge2 : q11EdgeS000G000082F00AtanP5 = N3.frac (16383104963372942378117134365120158977076464764112483881103115005672834517261760933249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46d1cad79c3a7bae
  have hBridge3 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (332230593 : Int) * (332230593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110377166925131649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F00AtanDown ^ 2) = (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanDown) := pow_two q11EdgeS000G000082F00AtanDown
  have hBridge10 : (q11EdgeS000G000082F00AtanDown ^ 2) = N3.frac (110377166925131649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16383104963372942378117134365120158977076464764112483881103115005672834517261760933249 : Int) * (110377166925131649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1808320711294168091283164491512658427717339903566497522330621022509086121437085003440031649154426297601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F00AtanP5 * (q11EdgeS000G000082F00AtanDown ^ 2)) = N3.frac (1808320711294168091283164491512658427717339903566497522330621022509086121437085003440031649154426297601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1808320711294168091283164491512658427717339903566497522330621022509086121437085003440031649154426297601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1808320711294168091283164491512658427717339903566497522330621022509086121437085003440031649154426297601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F00AtanP5 * (q11EdgeS000G000082F00AtanDown ^ 2)) = q11EdgeS000G000082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F00AtanDown ^ 2) 5 q11EdgeS000G000082F00AtanP5 q11EdgeS000G000082F00AtanP6 q11EdgeS000G000082F00AtanP5_exact hBridge19
def q11EdgeS000G000082F00AtanSeries : QI := ⟨((5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Rat) / (5005 * 2 ^ 520)), ((5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G000082F00AtanShifted : QI := ⟨((5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Rat) / (5005 * 2 ^ 520)), ((5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G000082F00AtanPositive : QI := ⟨((514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G000082F00AtanValue : QI := ⟨((863388297797 : Rat) / 549755813888), ((431694148899 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2b8f62a4a53c3178 : q11EdgeS000G000082F00AtanSeries.lo = N3.frac (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d9270fabd4f2ff8 : q11EdgeS000G000082F00AtanSeries.hi = N3.frac (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanSeries_exact : atser q11EdgeS000G000082F00AtanRatio = q11EdgeS000G000082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082F00AtanRatio q11EdgeS000G000082F00AtanDown q11EdgeS000G000082F00AtanUp q11EdgeS000G000082F00AtanH0 q11EdgeS000G000082F00AtanP6 q11EdgeS000G000082F00AtanSeries
    q11EdgeS000G000082F00AtanDown_exact q11EdgeS000G000082F00AtanUp_exact q11EdgeS000G000082F00AtanH0_exact q11EdgeS000G000082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F00AtanDown = N3.frac (332230593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082F00AtanUp = N3.frac (166115297) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082F00AtanH0 = N3.frac (994166172807056104064472792715602089268072183147285097947221091036856316519612312314142191423992570245885632523410744985437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4eb797676d28bf9
  have hBridge7 : q11EdgeS000G000082F00AtanP6 = N3.frac (1808320711294168091283164491512658427717339903566497522330621022509086121437085003440031649154426297601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2499ee8ad6b294aa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (332230593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332230593 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (332230593 : Int) * (994166172807056104064472792715602089268072183147285097947221091036856316519612312314142191423992570245885632523410744985437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (330292417132228724037609506156270562469570557373827134431068345777281758893106494650228662543112566040384739503432838189083510874141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanH0) = N3.frac (330292417132228724037609506156270562469570557373827134431068345777281758893106494650228662543112566040384739503432838189083510874141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (332230593 : Int) * (1808320711294168091283164491512658427717339903566497522330621022509086121437085003440031649154426297601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (600779462247443262408683869931793976446979472544460286776932964366460030013112762884288754737342997426774707393 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanP6) = N3.frac (600779462247443262408683869931793976446979472544460286776932964366460030013112762884288754737342997426774707393) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (600779462247443262408683869931793976446979472544460286776932964366460030013112762884288754737342997426774707393 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (600779462247443262408683869931793976446979472544460286776932964366460030013112762884288754737342997426774707393 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanP6) / (13 : Rat)) = N3.frac (600779462247443262408683869931793976446979472544460286776932964366460030013112762884288754737342997426774707393) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((330292417132228724037609506156270562469570557373827134431068345777281758893106494650228662543112566040384739503432838189083510874141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (600779462247443262408683869931793976446979472544460286776932964366460030013112762884288754737342997426774707393 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanH0) - ((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanP6) / (13 : Rat))) = N3.frac (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((330292417132228724037609506156270562469570557373827134431068345777281758893106494650228662543112566040384739503432838189083510874141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (600779462247443262408683869931793976446979472544460286776932964366460030013112762884288754737342997426774707393 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (5190887404222995764330363743554036265030183941326593857766970917988637190493807407134919378942951009913052082825944491649785874563789806987179005447950478913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanH0) + ((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanP6) / (13 : Rat))) = N3.frac (5190887404222995764330363743554036265030183941326593857766970917988637190493807407134919378942951009913052082825944491649785874563789806987179005447950478913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((166115297 : Int) * 1099511627776 - (332230593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G000082F00AtanUp - q11EdgeS000G000082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((5190887404222995764330363743554036265030183941326593857766970917988637190493807407134919378942951009913052082825944491649785874563789806987179005447950478913 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanH0) + ((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F00AtanUp - q11EdgeS000G000082F00AtanDown)) = N3.frac (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082F00AtanSeries.lo = N3.frac (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b8f62a4a53c3178
  have hBridge52 : q11EdgeS000G000082F00AtanSeries.hi = N3.frac (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d9270fabd4f2ff8
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanH0) - ((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanP6) / (13 : Rat))) = q11EdgeS000G000082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanH0) + ((q11EdgeS000G000082F00AtanDown * q11EdgeS000G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F00AtanUp - q11EdgeS000G000082F00AtanDown)) = q11EdgeS000G000082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_03b85e3ffa2ed471 : q11EdgeS000G000082F00AtanShifted.lo = N3.frac (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84d89a052748be7a : q11EdgeS000G000082F00AtanShifted.hi = N3.frac (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanShifted_exact : atanS q11EdgeS000G000082F00AtanReduced = q11EdgeS000G000082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082F00AtanReduced q11EdgeS000G000082F00AtanRatio q11EdgeS000G000082F00AtanIndex q11EdgeS000G000082F00AtanSeries q11EdgeS000G000082F00AtanShifted
    q11EdgeS000G000082F00AtanIndex_exact q11EdgeS000G000082F00AtanRatio_exact q11EdgeS000G000082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F00AtanSeries.lo = N3.frac (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b8f62a4a53c3178
  have hBridge5 : q11EdgeS000G000082F00AtanSeries.hi = N3.frac (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d9270fabd4f2ff8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082F00AtanSeries.lo) = N3.frac (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082F00AtanSeries.hi) = N3.frac (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082F00AtanShifted.lo = N3.frac (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b85e3ffa2ed471
  have hBridge17 : q11EdgeS000G000082F00AtanShifted.hi = N3.frac (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84d89a052748be7a
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082F00AtanSeries.lo) = q11EdgeS000G000082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082F00AtanSeries.hi) = q11EdgeS000G000082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d6f8fec8503d393e : q11EdgeS000G000082F00AtanPositive.lo = N3.frac (514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f614587e1e1e2772 : q11EdgeS000G000082F00AtanPositive.hi = N3.frac (514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F00AtanPositive_exact : atanP q11EdgeS000G000082F00AtanMagnitude = q11EdgeS000G000082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082F00AtanMagnitude q11EdgeS000G000082F00AtanReduced q11EdgeS000G000082F00AtanShifted q11EdgeS000G000082F00AtanPositive
    q11EdgeS000G000082F00AtanReduced_exact q11EdgeS000G000082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F00AtanMagnitude = N3.frac (83040001469843759307) (25091530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25091530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25091529999999999 rfl
  have hInt7 : (1 : Int) * 25091530000000000 < (83040001469843759307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83014909939843759306 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082F00AtanShifted.lo = N3.frac (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b85e3ffa2ed471
  have hBridge24 : q11EdgeS000G000082F00AtanShifted.hi = N3.frac (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84d89a052748be7a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (5190887419847347258661904861618930400144981301598327561805151528038717773418792959927846307645083055745829398480878281912426022155506925262016873405932809793 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F00AtanShifted.hi) = N3.frac (514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (5190887404222995764330363743554036265030183478726407927235658863302057343012445542960725519708530191674669520651721381552958453661448659233070986831425786303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F00AtanShifted.lo) = N3.frac (514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082F00AtanPositive.lo = N3.frac (514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6f8fec8503d393e
  have hBridge46 : q11EdgeS000G000082F00AtanPositive.hi = N3.frac (514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f614587e1e1e2772
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F00AtanShifted.hi) = q11EdgeS000G000082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F00AtanShifted.lo) = q11EdgeS000G000082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082F00AtanValue_exact : atanI q11EdgeS000G000082F00AtanArgument = q11EdgeS000G000082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082F00AtanArgument q11EdgeS000G000082F00AtanMagnitude q11EdgeS000G000082F00AtanPositive q11EdgeS000G000082F00AtanValue
    q11EdgeS000G000082F00AtanMagnitude_exact q11EdgeS000G000082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F00AtanArgument = N3.frac (83040001469843759307) (25091530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25091530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25091529999999999 rfl
  have hInt7 : (0 : Int) * 25091530000000000 ≤ (83040001469843759307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83040001469843759307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F00AtanPositive.lo = N3.frac (514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6f8fec8503d393e
  have hBridge10 : q11EdgeS000G000082F00AtanPositive.hi = N3.frac (514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f614587e1e1e2772
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726776595594 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 304571057596382967818007783739069711860931306163359125243895025709566174712765168022052917937340883655927012275203549240526681204651604461862910553830619128901416527748661248 rfl
  have hInt13 : (514598168978888859564686665801093440903835433517668942929545818002442918545835300157796786171351040834264170181250932817895239224115246358253975542284283195948815731325249923 : Int) * 1099511627776 < ((1726776595594 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23095342254020833370312504913372963275954562645551660183382440236856818307342754921762418304482122474876744805965213867495966175591523382775275057865918471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G000082F00AtanPositive.lo) = N3.frac (1726776595594) 1099511627776 := root129_rdn_cert (1726776595594 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726776595596 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 304571059397748051153103615416409340039827493700641872793083148606161035948311325325728502091187379042212874915889700052190313038932425585059648070874095807319828135344603135 rfl
  have hInt17 : (514598168979186870420937949863296831944519672553683077379803182310948544639994513633024642423452933767466049441916933317992759817086665931126489022688583151873704962606388861 : Int) * 1099511627776 ≤ (1726776595596 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23095340452655750035216673236033335097058375108268912634194317340261957071796597618086834150635627088590882165279063055832334341310702259578537540822441792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G000082F00AtanPositive.hi) = N3.frac (1726776595596) 1099511627776 := root129_rup_cert (1726776595596 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082F00AtanValue.lo = N3.frac (863388297797) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G000082F00AtanValue.hi = N3.frac (431694148899) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726776595594 : Int) * 549755813888 = (863388297797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082F00AtanPositive.lo) = q11EdgeS000G000082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726776595596 : Int) * 274877906944 = (431694148899 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082F00AtanPositive.hi) = q11EdgeS000G000082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082F00 : EV := ⟨⟨((53837940827 : Rat) / 274877906944), ((215351763311 : Rat) / 1099511627776)⟩, ⟨((1173085578319 : Rat) / 1099511627776), ((73317848645 : Rat) / 68719476736)⟩, ⟨((863388297797 : Rat) / 549755813888), ((431694148899 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G000082F00AtU_exact : edge q11EdgeS000G000082F00U q11EdgeS000G000082Y = q11EdgeS000G000082F00 := by
  refine q11Edge082_exact q11EdgeS000G000082F00U q11EdgeS000G000082Y q11EdgeS000G000082F00LogArgument q11EdgeS000G000082F00AtanArgument q11EdgeS000G000082F00LogValue q11EdgeS000G000082F00AtanValue q11EdgeS000G000082F00
    q11EdgeS000G000082F00LogArgument_exact q11EdgeS000G000082F00AtanArgument_exact q11EdgeS000G000082F00LogValue_exact q11EdgeS000G000082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F00U = N3.frac (581280010288906315149) (200000029413683005000) := rfl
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
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (581280010288906315149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581280010288906315149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082F00LogValue.lo = N3.frac (1173085578319) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G000082F00LogValue.hi = N3.frac (73317848645) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1173085578319 : Int) * (1099511627776 : Int) = (1173085578319 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.lo) = N3.frac (1173085578319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (73317848645 : Int) * (68719476736 : Int) = (73317848645 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.hi) = N3.frac (73317848645) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082F00AtanValue.lo = N3.frac (863388297797) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G000082F00AtanValue.hi = N3.frac (431694148899) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1173085578319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73573950543 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.lo) - (1 : Rat)) = N3.frac (73573950543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581280010288906315149 : Int) * (73573950543 : Int) * (219902357895886479714817146880000 : Int) = (42767066728630524372332897675907 : Int) * 200000029413683005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.lo) - (1 : Rat))) = N3.frac (42767066728630524372332897675907) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (863388297797 : Int) * (171798717106161312277200896 : Int) = (236947083798057056046875 : Int) * 40000005882736601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082F00AtanValue.lo) = N3.frac (236947083798057056046875) (171798717106161312277200896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((42767066728630524372332897675907 : Int) * 171798717106161312277200896 + (236947083798057056046875 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (43070358995892037404072897675907 : Int) * 219902357895886479714817146880000 * 171798717106161312277200896 := rfl
  have hBridge57 : ((q11EdgeS000G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F00AtanValue.lo)) = N3.frac (43070358995892037404072897675907) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((73317848645 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (4598371909 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.hi) - (1 : Rat)) = N3.frac (4598371909) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13743897368492904982176071680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581280010288906315149 : Int) * (4598371909 : Int) * (13743897368492904982176071680000 : Int) = (2672941670575737773913862749441 : Int) * 200000029413683005000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.hi) - (1 : Rat))) = N3.frac (2672941670575737773913862749441) (13743897368492904982176071680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6607642965621588933738496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (431694148899 : Int) * (6607642965621588933738496 : Int) = (9113349376858903640625 : Int) * 40000005882736601 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082F00AtanValue.hi) = N3.frac (9113349376858903640625) (6607642965621588933738496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13743897368492904982176071680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6607642965621588933738496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13743897368492904982176071680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2672941670575737773913862749441 : Int) * 6607642965621588933738496 + (9113349376858903640625 : Int) * 13743897368492904982176071680000) * (13743897368492904982176071680000 : Int) = (2691897437279604293486362749441 : Int) * 13743897368492904982176071680000 * 6607642965621588933738496 := rfl
  have hBridge77 : ((q11EdgeS000G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F00AtanValue.hi)) = N3.frac (2691897437279604293486362749441) (13743897368492904982176071680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (215351763308 : Int) * 219902357895886479714817146880000 ≤ (43070358995892037404072897675907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3888856926623620399962188152832 rfl
  have hInt80 : (43070358995892037404072897675907 : Int) * 1099511627776 < ((215351763308 : Int)+1) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216013500969262859314854958727167 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F00AtanValue.lo))) = N3.frac (215351763308) 1099511627776 := root129_rdn_cert (215351763308 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13743897368492904982176071680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((215351763311 : Int)-1) * 13743897368492904982176071680000 < (2691897437279604293486362749441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12724656840447983518530683273215 rfl
  have hInt84 : (2691897437279604293486362749441 : Int) * 1099511627776 ≤ (215351763311 : Int) * 13743897368492904982176071680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019240528044921463645388406784 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F00AtanValue.hi))) = N3.frac (215351763311) 1099511627776 := root129_rup_cert (215351763311 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082F00.g.lo = N3.frac (53837940827) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (215351763308 : Int) * 274877906944 = (53837940827 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F00AtanValue.lo))) = q11EdgeS000G000082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082F00.g.hi = N3.frac (215351763311) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (215351763311 : Int) * 1099511627776 = (215351763311 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F00AtanValue.hi))) = q11EdgeS000G000082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082F00.l.lo = N3.frac (1173085578319) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1173085578319 : Int) * 1099511627776 = (1173085578319 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.lo) = q11EdgeS000G000082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082F00.l.hi = N3.frac (73317848645) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (73317848645 : Int) * 68719476736 = (73317848645 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F00LogValue.hi) = q11EdgeS000G000082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082F00.a.lo = N3.frac (863388297797) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (863388297797 : Int) * 549755813888 = (863388297797 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G000082F00AtanValue.lo = q11EdgeS000G000082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082F00.a.hi = N3.frac (431694148899) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (431694148899 : Int) * 274877906944 = (431694148899 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G000082F00AtanValue.hi = q11EdgeS000G000082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082F00_exact : edge (q11EdgeS000G000082X + frequencyEdge 0) q11EdgeS000G000082Y = q11EdgeS000G000082F00 := by
  rw [q11EdgeS000G000082F00U_exact]
  exact q11EdgeS000G000082F00AtU_exact

end Li2Lean.P0.Q11Data
end
