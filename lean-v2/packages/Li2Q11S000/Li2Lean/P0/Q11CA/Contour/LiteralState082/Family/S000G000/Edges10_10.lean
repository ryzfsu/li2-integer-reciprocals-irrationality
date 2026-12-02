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
def q11EdgeS000G000082F01U : Rat := ((781280039702589320149 : Rat) / 200000029413683005000)
def q11EdgeS000G000082F01LogArgument : Rat := ((610398531287338553691720164409434017382201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082F01AtanArgument : Rat := ((781280039702589320149 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082F01U_exact : q11EdgeS000G000082X + frequencyEdge 1 = q11EdgeS000G000082F01U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 2 + (3 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (781280039702589320149 : Int) * 200000029413683005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G000082X + frequencyEdge 1) = N3.frac (781280039702589320149) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082F01U = N3.frac (781280039702589320149) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (781280039702589320149 : Int) * 200000029413683005000 = (781280039702589320149 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X + frequencyEdge 1) = q11EdgeS000G000082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082F01LogArgument_exact : q11EdgeS000G000082F01U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082F01LogArgument := by
  have hBridge1 : q11EdgeS000G000082F01U = N3.frac (781280039702589320149) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (781280039702589320149 : Int) * (781280039702589320149 : Int) * (40000011765474067164747918625830025000000 : Int) = (610398500437679544387620164409434017382201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082F01U * q11EdgeS000G000082F01U) = N3.frac (610398500437679544387620164409434017382201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01U ^ 2) = (q11EdgeS000G000082F01U * q11EdgeS000G000082F01U) := pow_two q11EdgeS000G000082F01U
  have hBridge8 : (q11EdgeS000G000082F01U ^ 2) = N3.frac (610398500437679544387620164409434017382201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((610398500437679544387620164409434017382201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (610398531287338553691720164409434017382201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082F01U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (610398531287338553691720164409434017382201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082F01LogArgument = N3.frac (610398531287338553691720164409434017382201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (610398531287338553691720164409434017382201 : Int) * 40000011765474067164747918625830025000000 = (610398531287338553691720164409434017382201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082F01U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082F01AtanArgument_exact : q11EdgeS000G000082F01U / q11EdgeS000G000082Y = q11EdgeS000G000082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G000082F01U = N3.frac (781280039702589320149) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (781280039702589320149 : Int) * 40000005882736601 * (175640710000000000 : Int) = (781280039702589320149 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082F01U / q11EdgeS000G000082Y) = N3.frac (781280039702589320149) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082F01AtanArgument = N3.frac (781280039702589320149) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781280039702589320149 : Int) * 175640710000000000 = (781280039702589320149 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082F01U / q11EdgeS000G000082Y) = q11EdgeS000G000082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082F01LogK : Int := 4
def q11EdgeS000G000082F01LogDown : Rat := ((1048656383313 : Rat) / 1099511627776)
def q11EdgeS000G000082F01LogUp : Rat := ((524328191657 : Rat) / 549755813888)
def q11EdgeS000G000082F01LogY : Rat := ((-50855244463 : Rat) / 2148168011089)
theorem q11EdgeS000G000082F01LogK_exact : logRed q11EdgeS000G000082F01LogArgument = q11EdgeS000G000082F01LogK := by
  have hBridge1 : q11EdgeS000G000082F01LogArgument = N3.frac (610398531287338553691720164409434017382201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16568656793343939503501388640109611457801 : Int) * 610398531287338553691720164409434017382201 + (-252837019932843097280553579299230459029816 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082F01LogArgument.num = (610398531287338553691720164409434017382201 : Int) ∧ q11EdgeS000G000082F01LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (16568656793343939503501388640109611457801) (-252837019932843097280553579299230459029816) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 610398531287338553691720164409434017382201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (610398531287338553691720164409434017382201 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 610398531287338553691720164409434017382201 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40000011765474067164747918625830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40000011765474067164747918625830025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40000011765474067164747918625830025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (640000188247585074635966698013280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (610398531287338553691720164409434017382201 : Int) * 1 * (640000188247585074635966698013280400000000 : Int) = (610398531287338553691720164409434017382201 : Int) * 40000011765474067164747918625830025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082F01LogArgument / pow2z (4 : Int)) = N3.frac (610398531287338553691720164409434017382201) (640000188247585074635966698013280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (640000188247585074635966698013280400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640000188247585074635966698013280399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (610398531287338553691720164409434017382201 : Int) * 3 ≤ (4 : Int) * 640000188247585074635966698013280400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 728805159128324637468706298824819547853397 rfl
  have hBridge42 : (q11EdgeS000G000082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (640000188247585074635966698013280400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640000188247585074635966698013280399999999 rfl
  have hInt45 : (2 : Int) * 640000188247585074635966698013280400000000 ≤ (610398531287338553691720164409434017382201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551195217366845511803227097201741252146603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G000082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 610398531287338553691720164409434017382201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G000082F01LogDown_exact : rdn (q11EdgeS000G000082F01LogArgument / pow2z q11EdgeS000G000082F01LogK) = q11EdgeS000G000082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F01LogArgument = N3.frac (610398531287338553691720164409434017382201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (640000188247585074635966698013280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610398531287338553691720164409434017382201 : Int) * 1 * (640000188247585074635966698013280400000000 : Int) = (610398531287338553691720164409434017382201 : Int) * 40000011765474067164747918625830025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F01LogArgument / pow2z q11EdgeS000G000082F01LogK) = N3.frac (610398531287338553691720164409434017382201) (640000188247585074635966698013280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (640000188247585074635966698013280400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048656383313 : Int) * 640000188247585074635966698013280400000000 ≤ (610398531287338553691720164409434017382201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 469546174352804455181651475820934639614976 rfl
  have hInt18 : (610398531287338553691720164409434017382201 : Int) * 1099511627776 < ((1048656383313 : Int)+1) * 640000188247585074635966698013280400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170454013894780619454315222192345760385023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082F01LogArgument / pow2z q11EdgeS000G000082F01LogK)) = N3.frac (1048656383313) 1099511627776 := root129_rdn_cert (1048656383313 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F01LogDown = N3.frac (1048656383313) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048656383313 : Int) * 1099511627776 = (1048656383313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082F01LogArgument / pow2z q11EdgeS000G000082F01LogK)) = q11EdgeS000G000082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F01LogUp_exact : rup (q11EdgeS000G000082F01LogArgument / pow2z q11EdgeS000G000082F01LogK) = q11EdgeS000G000082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F01LogArgument = N3.frac (610398531287338553691720164409434017382201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (640000188247585074635966698013280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610398531287338553691720164409434017382201 : Int) * 1 * (640000188247585074635966698013280400000000 : Int) = (610398531287338553691720164409434017382201 : Int) * 40000011765474067164747918625830025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F01LogArgument / pow2z q11EdgeS000G000082F01LogK) = N3.frac (610398531287338553691720164409434017382201) (640000188247585074635966698013280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (640000188247585074635966698013280400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048656383314 : Int)-1) * 640000188247585074635966698013280400000000 < (610398531287338553691720164409434017382201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469546174352804455181651475820934639614975 rfl
  have hInt18 : (610398531287338553691720164409434017382201 : Int) * 1099511627776 ≤ (1048656383314 : Int) * 640000188247585074635966698013280400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170454013894780619454315222192345760385024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082F01LogArgument / pow2z q11EdgeS000G000082F01LogK)) = N3.frac (1048656383314) 1099511627776 := root129_rup_cert (1048656383314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F01LogUp = N3.frac (524328191657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048656383314 : Int) * 549755813888 = (524328191657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082F01LogArgument / pow2z q11EdgeS000G000082F01LogK)) = q11EdgeS000G000082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F01LogY_exact : logCoordinate q11EdgeS000G000082F01LogDown = q11EdgeS000G000082F01LogY := by
  have hBridge1 : q11EdgeS000G000082F01LogDown = N3.frac (1048656383313) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048656383313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50855244463 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082F01LogDown - (1 : Rat)) = N3.frac (-50855244463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048656383313 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148168011089 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082F01LogDown + (1 : Rat)) = N3.frac (2148168011089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50855244463 : Int) * 1099511627776 * (2148168011089 : Int) = (-50855244463 : Int) * 1099511627776 * (2148168011089 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082F01LogDown - (1 : Rat)) / (q11EdgeS000G000082F01LogDown + (1 : Rat))) = N3.frac (-50855244463) (2148168011089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082F01LogDown = ((q11EdgeS000G000082F01LogDown - (1 : Rat)) / (q11EdgeS000G000082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082F01LogDown = N3.frac (-50855244463) (2148168011089) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt23 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50855244463 : Int) * 2148168011089 = (-50855244463 : Int) * 2148168011089 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082F01LogDown = q11EdgeS000G000082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082F01LogH0 : Rat := ((7252151078301354689750744086313558885916119103175919728367316541074193816139033202091311820168756922988212713227422360283479788 : Rat) / 7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465)
def q11EdgeS000G000082F01LogH1 : Rat := ((523930907103219596824296312267972508921511598327670852068394850372342430532433706559548565976505626467 : Rat) / 1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665)
def q11EdgeS000G000082F01LogH2 : Rat := ((68126582397079827837566214908474242427864338399832265637521613985688966314848 : Rat) / 340496545065133908781796544996893207877997160695770269971772213572779819989865)
def q11EdgeS000G000082F01LogH3 : Rat := ((2109101745493799993747636755931349929275575518675375 : Rat) / 14757276517626655086944400522772618849773920497121013)
def q11EdgeS000G000082F01LogH4 : Rat := ((50784160145531293726050452 : Rat) / 456847954582740932669626179)
def q11EdgeS000G000082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F01LogP1 : Rat := ((2586255889391492158369 : Rat) / 4614625803866070026965921)
def q11EdgeS000G000082F01LogP2 : Rat := ((6688719525412178121311559880146418176740161 : Rat) / 21294771309706572997033766988127877128100895378241)
def q11EdgeS000G000082F01LogP3 : Rat := ((17298740265085112062287465100874550286439592412814588342374557409 : Rat) / 98267401173198819273245756131859511653101633678432978346831807668911924961)
def q11EdgeS000G000082F01LogP4 : Rat := ((44738968889630113320758789160771941208206172721541911391606366987161273023680510305921 : Rat) / 453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081)
def q11EdgeS000G000082F01LogP5 : Rat := ((115706421776108627101354600821557717117062598737013533670363405502834754752077030721543755646713360770402849 : Rat) / 2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601)
def q11EdgeS000G000082F01LogP6 : Rat := ((299246414758876933142865965153708564846659299664112386744514743957575614860327905571063873455415319113242090177702545008636793281 : Rat) / 9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521)
theorem q11EdgeS000G000082F01LogH6_exact : hsum (q11EdgeS000G000082F01LogY ^ 2) 6 0 = q11EdgeS000G000082F01LogH6 := by
  have hBridge1 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt2 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge6 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge8 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082F01LogH5_exact : hsum (q11EdgeS000G000082F01LogY ^ 2) 5 1 = q11EdgeS000G000082F01LogH5 := by
  have hBridge1 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt2 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge6 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge8 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586255889391492158369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4614625803866070026965921 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH6)) = q11EdgeS000G000082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 5 0 q11EdgeS000G000082F01LogH6 q11EdgeS000G000082F01LogH5 q11EdgeS000G000082F01LogH6_exact hBridge32
theorem q11EdgeS000G000082F01LogH4_exact : hsum (q11EdgeS000G000082F01LogY ^ 2) 4 2 = q11EdgeS000G000082F01LogH4 := by
  have hBridge1 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt2 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge6 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge8 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F01LogH4 = N3.frac (50784160145531293726050452) (456847954582740932669626179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50760883842526770296625131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586255889391492158369 : Int) * (1 : Int) * (50760883842526770296625131 : Int) = (2586255889391492158369 : Int) * 4614625803866070026965921 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH5) = N3.frac (2586255889391492158369) (50760883842526770296625131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50760883842526770296625131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456847954582740932669626179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50760883842526770296625131 + (2586255889391492158369 : Int) * 9) * (456847954582740932669626179 : Int) = (50784160145531293726050452 : Int) * 9 * 50760883842526770296625131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH5)) = N3.frac (50784160145531293726050452) (456847954582740932669626179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456847954582740932669626179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456847954582740932669626179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50784160145531293726050452 : Int) * 456847954582740932669626179 = (50784160145531293726050452 : Int) * 456847954582740932669626179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH5)) = q11EdgeS000G000082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 4 1 q11EdgeS000G000082F01LogH5 q11EdgeS000G000082F01LogH4 q11EdgeS000G000082F01LogH5_exact hBridge32
theorem q11EdgeS000G000082F01LogH3_exact : hsum (q11EdgeS000G000082F01LogY ^ 2) 3 3 = q11EdgeS000G000082F01LogH3 := by
  have hBridge1 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt2 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge6 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge8 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F01LogH3 = N3.frac (2109101745493799993747636755931349929275575518675375) (14757276517626655086944400522772618849773920497121013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F01LogH4 = N3.frac (50784160145531293726050452) (456847954582740932669626179) := rfl
  have hInt19 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456847954582740932669626179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2108182359660950726706342931824659835681988642445859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586255889391492158369 : Int) * (50784160145531293726050452 : Int) * (2108182359660950726706342931824659835681988642445859 : Int) = (131340833264181005899117729527156227655268032788 : Int) * 4614625803866070026965921 * 456847954582740932669626179 := rfl
  have hBridge23 : ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH4) = N3.frac (131340833264181005899117729527156227655268032788) (2108182359660950726706342931824659835681988642445859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2108182359660950726706342931824659835681988642445859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14757276517626655086944400522772618849773920497121013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2108182359660950726706342931824659835681988642445859 + (131340833264181005899117729527156227655268032788 : Int) * 7) * (14757276517626655086944400522772618849773920497121013 : Int) = (2109101745493799993747636755931349929275575518675375 : Int) * 7 * 2108182359660950726706342931824659835681988642445859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH4)) = N3.frac (2109101745493799993747636755931349929275575518675375) (14757276517626655086944400522772618849773920497121013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14757276517626655086944400522772618849773920497121013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14757276517626655086944400522772618849773920497121013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2109101745493799993747636755931349929275575518675375 : Int) * 14757276517626655086944400522772618849773920497121013 = (2109101745493799993747636755931349929275575518675375 : Int) * 14757276517626655086944400522772618849773920497121013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH4)) = q11EdgeS000G000082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 3 2 q11EdgeS000G000082F01LogH4 q11EdgeS000G000082F01LogH3 q11EdgeS000G000082F01LogH4_exact hBridge32
theorem q11EdgeS000G000082F01LogH2_exact : hsum (q11EdgeS000G000082F01LogY ^ 2) 2 4 = q11EdgeS000G000082F01LogH2 := by
  have hBridge1 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt2 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge6 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge8 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F01LogH2 = N3.frac (68126582397079827837566214908474242427864338399832265637521613985688966314848) (340496545065133908781796544996893207877997160695770269971772213572779819989865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F01LogH3 = N3.frac (2109101745493799993747636755931349929275575518675375) (14757276517626655086944400522772618849773920497121013) := rfl
  have hInt19 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14757276517626655086944400522772618849773920497121013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68099309013026781756359308999378641575599432139154053994354442714555963997973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586255889391492158369 : Int) * (2109101745493799993747636755931349929275575518675375 : Int) * (68099309013026781756359308999378641575599432139154053994354442714555963997973 : Int) = (5454676810609216241381181819120170452981252135642328633434254226600463375 : Int) * 4614625803866070026965921 * 14757276517626655086944400522772618849773920497121013 := rfl
  have hBridge23 : ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH3) = N3.frac (5454676810609216241381181819120170452981252135642328633434254226600463375) (68099309013026781756359308999378641575599432139154053994354442714555963997973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68099309013026781756359308999378641575599432139154053994354442714555963997973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340496545065133908781796544996893207877997160695770269971772213572779819989865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68099309013026781756359308999378641575599432139154053994354442714555963997973 + (5454676810609216241381181819120170452981252135642328633434254226600463375 : Int) * 5) * (340496545065133908781796544996893207877997160695770269971772213572779819989865 : Int) = (68126582397079827837566214908474242427864338399832265637521613985688966314848 : Int) * 5 * 68099309013026781756359308999378641575599432139154053994354442714555963997973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH3)) = N3.frac (68126582397079827837566214908474242427864338399832265637521613985688966314848) (340496545065133908781796544996893207877997160695770269971772213572779819989865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340496545065133908781796544996893207877997160695770269971772213572779819989865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340496545065133908781796544996893207877997160695770269971772213572779819989865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68126582397079827837566214908474242427864338399832265637521613985688966314848 : Int) * 340496545065133908781796544996893207877997160695770269971772213572779819989865 = (68126582397079827837566214908474242427864338399832265637521613985688966314848 : Int) * 340496545065133908781796544996893207877997160695770269971772213572779819989865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH3)) = q11EdgeS000G000082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 2 3 q11EdgeS000G000082F01LogH3 q11EdgeS000G000082F01LogH2 q11EdgeS000G000082F01LogH3_exact hBridge32
theorem q11EdgeS000G000082F01LogH1_exact : hsum (q11EdgeS000G000082F01LogY ^ 2) 1 5 = q11EdgeS000G000082F01LogH1 := by
  have hBridge1 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt2 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge6 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge8 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F01LogH1 = N3.frac (523930907103219596824296312267972508921511598327670852068394850372342430532433706559548565976505626467) (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F01LogH2 = N3.frac (68126582397079827837566214908474242427864338399832265637521613985688966314848) (340496545065133908781796544996893207877997160695770269971772213572779819989865) := rfl
  have hInt19 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340496545065133908781796544996893207877997160695770269971772213572779819989865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586255889391492158369 : Int) * (68126582397079827837566214908474242427864338399832265637521613985688966314848 : Int) * (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 : Int) = (176192774948562463932948062337400832898350089836381798244527154917273539305244098239980379532162912 : Int) * 4614625803866070026965921 * 340496545065133908781796544996893207877997160695770269971772213572779819989865 := rfl
  have hBridge23 : ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH2) = N3.frac (176192774948562463932948062337400832898350089836381798244527154917273539305244098239980379532162912) (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 + (176192774948562463932948062337400832898350089836381798244527154917273539305244098239980379532162912 : Int) * 3) * (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 : Int) = (523930907103219596824296312267972508921511598327670852068394850372342430532433706559548565976505626467 : Int) * 3 * 1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH2)) = N3.frac (523930907103219596824296312267972508921511598327670852068394850372342430532433706559548565976505626467) (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (523930907103219596824296312267972508921511598327670852068394850372342430532433706559548565976505626467 : Int) * 1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 = (523930907103219596824296312267972508921511598327670852068394850372342430532433706559548565976505626467 : Int) * 1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH2)) = q11EdgeS000G000082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 1 4 q11EdgeS000G000082F01LogH2 q11EdgeS000G000082F01LogH1 q11EdgeS000G000082F01LogH2_exact hBridge32
theorem q11EdgeS000G000082F01LogH0_exact : hsum (q11EdgeS000G000082F01LogY ^ 2) 0 6 = q11EdgeS000G000082F01LogH0 := by
  have hBridge1 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt2 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge6 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge8 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F01LogH0 = N3.frac (7252151078301354689750744086313558885916119103175919728367316541074193816139033202091311820168756922988212713227422360283479788) (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F01LogH1 = N3.frac (523930907103219596824296312267972508921511598327670852068394850372342430532433706559548565976505626467) (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665) := rfl
  have hInt19 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2586255889391492158369 : Int) * (523930907103219596824296312267972508921511598327670852068394850372342430532433706559548565976505626467 : Int) * (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 : Int) = (1355019394129928454805109509313748588637760180985979976858900845325609661670673220523232325577647173412334000013038321952323 : Int) * 4614625803866070026965921 * 1571264142984813103081090092616905324265839744713503410810450969652275470979385387383925756790920390665 := rfl
  have hBridge23 : ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH1) = N3.frac (1355019394129928454805109509313748588637760180985979976858900845325609661670673220523232325577647173412334000013038321952323) (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 + (1355019394129928454805109509313748588637760180985979976858900845325609661670673220523232325577647173412334000013038321952323 : Int) * 1) * (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 : Int) = (7252151078301354689750744086313558885916119103175919728367316541074193816139033202091311820168756922988212713227422360283479788 : Int) * 1 * 7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH1)) = N3.frac (7252151078301354689750744086313558885916119103175919728367316541074193816139033202091311820168756922988212713227422360283479788) (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7252151078301354689750744086313558885916119103175919728367316541074193816139033202091311820168756922988212713227422360283479788 : Int) * 7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 = (7252151078301354689750744086313558885916119103175919728367316541074193816139033202091311820168756922988212713227422360283479788 : Int) * 7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F01LogY ^ 2) * q11EdgeS000G000082F01LogH1)) = q11EdgeS000G000082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 0 5 q11EdgeS000G000082F01LogH1 q11EdgeS000G000082F01LogH0 q11EdgeS000G000082F01LogH1_exact hBridge32
theorem q11EdgeS000G000082F01LogP0_exact : (q11EdgeS000G000082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F01LogP0 := by
  have hBridge1 : q11EdgeS000G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082F01LogP1_exact : (q11EdgeS000G000082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F01LogP1 := by
  have hBridge1 : q11EdgeS000G000082F01LogP1 = N3.frac (2586255889391492158369) (4614625803866070026965921) := rfl
  have hBridge2 : q11EdgeS000G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt4 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge8 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge10 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2586255889391492158369 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 1 * 4614625803866070026965921 := rfl
  have hBridge15 : (q11EdgeS000G000082F01LogP0 * (q11EdgeS000G000082F01LogY ^ 2)) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2586255889391492158369 : Int) * 4614625803866070026965921 = (2586255889391492158369 : Int) * 4614625803866070026965921 := rfl
  have hBridge19 : (q11EdgeS000G000082F01LogP0 * (q11EdgeS000G000082F01LogY ^ 2)) = q11EdgeS000G000082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 0 q11EdgeS000G000082F01LogP0 q11EdgeS000G000082F01LogP1 q11EdgeS000G000082F01LogP0_exact hBridge19
theorem q11EdgeS000G000082F01LogP2_exact : (q11EdgeS000G000082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F01LogP2 := by
  have hBridge1 : q11EdgeS000G000082F01LogP2 = N3.frac (6688719525412178121311559880146418176740161) (21294771309706572997033766988127877128100895378241) := rfl
  have hBridge2 : q11EdgeS000G000082F01LogP1 = N3.frac (2586255889391492158369) (4614625803866070026965921) := rfl
  have hBridge3 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt4 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge8 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge10 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge9.trans hBridge8
  have hInt11 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21294771309706572997033766988127877128100895378241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2586255889391492158369 : Int) * (2586255889391492158369 : Int) * (21294771309706572997033766988127877128100895378241 : Int) = (6688719525412178121311559880146418176740161 : Int) * 4614625803866070026965921 * 4614625803866070026965921 := rfl
  have hBridge15 : (q11EdgeS000G000082F01LogP1 * (q11EdgeS000G000082F01LogY ^ 2)) = N3.frac (6688719525412178121311559880146418176740161) (21294771309706572997033766988127877128100895378241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21294771309706572997033766988127877128100895378241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21294771309706572997033766988127877128100895378241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6688719525412178121311559880146418176740161 : Int) * 21294771309706572997033766988127877128100895378241 = (6688719525412178121311559880146418176740161 : Int) * 21294771309706572997033766988127877128100895378241 := rfl
  have hBridge19 : (q11EdgeS000G000082F01LogP1 * (q11EdgeS000G000082F01LogY ^ 2)) = q11EdgeS000G000082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 1 q11EdgeS000G000082F01LogP1 q11EdgeS000G000082F01LogP2 q11EdgeS000G000082F01LogP1_exact hBridge19
theorem q11EdgeS000G000082F01LogP3_exact : (q11EdgeS000G000082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F01LogP3 := by
  have hBridge1 : q11EdgeS000G000082F01LogP3 = N3.frac (17298740265085112062287465100874550286439592412814588342374557409) (98267401173198819273245756131859511653101633678432978346831807668911924961) := rfl
  have hBridge2 : q11EdgeS000G000082F01LogP2 = N3.frac (6688719525412178121311559880146418176740161) (21294771309706572997033766988127877128100895378241) := rfl
  have hBridge3 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt4 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge8 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge10 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge9.trans hBridge8
  have hInt11 : (21294771309706572997033766988127877128100895378241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98267401173198819273245756131859511653101633678432978346831807668911924961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6688719525412178121311559880146418176740161 : Int) * (2586255889391492158369 : Int) * (98267401173198819273245756131859511653101633678432978346831807668911924961 : Int) = (17298740265085112062287465100874550286439592412814588342374557409 : Int) * 21294771309706572997033766988127877128100895378241 * 4614625803866070026965921 := rfl
  have hBridge15 : (q11EdgeS000G000082F01LogP2 * (q11EdgeS000G000082F01LogY ^ 2)) = N3.frac (17298740265085112062287465100874550286439592412814588342374557409) (98267401173198819273245756131859511653101633678432978346831807668911924961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98267401173198819273245756131859511653101633678432978346831807668911924961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98267401173198819273245756131859511653101633678432978346831807668911924961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17298740265085112062287465100874550286439592412814588342374557409 : Int) * 98267401173198819273245756131859511653101633678432978346831807668911924961 = (17298740265085112062287465100874550286439592412814588342374557409 : Int) * 98267401173198819273245756131859511653101633678432978346831807668911924961 := rfl
  have hBridge19 : (q11EdgeS000G000082F01LogP2 * (q11EdgeS000G000082F01LogY ^ 2)) = q11EdgeS000G000082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 2 q11EdgeS000G000082F01LogP2 q11EdgeS000G000082F01LogP3 q11EdgeS000G000082F01LogP2_exact hBridge19
theorem q11EdgeS000G000082F01LogP4_exact : (q11EdgeS000G000082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F01LogP4 := by
  have hBridge1 : q11EdgeS000G000082F01LogP4 = N3.frac (44738968889630113320758789160771941208206172721541911391606366987161273023680510305921) (453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081) := rfl
  have hBridge2 : q11EdgeS000G000082F01LogP3 = N3.frac (17298740265085112062287465100874550286439592412814588342374557409) (98267401173198819273245756131859511653101633678432978346831807668911924961) := rfl
  have hBridge3 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt4 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge8 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge10 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge9.trans hBridge8
  have hInt11 : (98267401173198819273245756131859511653101633678432978346831807668911924961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17298740265085112062287465100874550286439592412814588342374557409 : Int) * (2586255889391492158369 : Int) * (453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081 : Int) = (44738968889630113320758789160771941208206172721541911391606366987161273023680510305921 : Int) * 98267401173198819273245756131859511653101633678432978346831807668911924961 * 4614625803866070026965921 := rfl
  have hBridge15 : (q11EdgeS000G000082F01LogP3 * (q11EdgeS000G000082F01LogY ^ 2)) = N3.frac (44738968889630113320758789160771941208206172721541911391606366987161273023680510305921) (453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44738968889630113320758789160771941208206172721541911391606366987161273023680510305921 : Int) * 453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081 = (44738968889630113320758789160771941208206172721541911391606366987161273023680510305921 : Int) * 453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081 := rfl
  have hBridge19 : (q11EdgeS000G000082F01LogP3 * (q11EdgeS000G000082F01LogY ^ 2)) = q11EdgeS000G000082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 3 q11EdgeS000G000082F01LogP3 q11EdgeS000G000082F01LogP4 q11EdgeS000G000082F01LogP3_exact hBridge19
theorem q11EdgeS000G000082F01LogP5_exact : (q11EdgeS000G000082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F01LogP5 := by
  have hBridge1 : q11EdgeS000G000082F01LogP5 = N3.frac (115706421776108627101354600821557717117062598737013533670363405502834754752077030721543755646713360770402849) (2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601) := rfl
  have hBridge2 : q11EdgeS000G000082F01LogP4 = N3.frac (44738968889630113320758789160771941208206172721541911391606366987161273023680510305921) (453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081) := rfl
  have hBridge3 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt4 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge8 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge10 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge9.trans hBridge8
  have hInt11 : (453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44738968889630113320758789160771941208206172721541911391606366987161273023680510305921 : Int) * (2586255889391492158369 : Int) * (2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601 : Int) = (115706421776108627101354600821557717117062598737013533670363405502834754752077030721543755646713360770402849 : Int) * 453467285132702194251396852126091002674124024448341532701428851270497971422622045421046394456254081 * 4614625803866070026965921 := rfl
  have hBridge15 : (q11EdgeS000G000082F01LogP4 * (q11EdgeS000G000082F01LogY ^ 2)) = N3.frac (115706421776108627101354600821557717117062598737013533670363405502834754752077030721543755646713360770402849) (2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115706421776108627101354600821557717117062598737013533670363405502834754752077030721543755646713360770402849 : Int) * 2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601 = (115706421776108627101354600821557717117062598737013533670363405502834754752077030721543755646713360770402849 : Int) * 2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601 := rfl
  have hBridge19 : (q11EdgeS000G000082F01LogP4 * (q11EdgeS000G000082F01LogY ^ 2)) = q11EdgeS000G000082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 4 q11EdgeS000G000082F01LogP4 q11EdgeS000G000082F01LogP5 q11EdgeS000G000082F01LogP4_exact hBridge19
theorem q11EdgeS000G000082F01LogP6_exact : (q11EdgeS000G000082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F01LogP6 := by
  have hBridge1 : q11EdgeS000G000082F01LogP6 = N3.frac (299246414758876933142865965153708564846659299664112386744514743957575614860327905571063873455415319113242090177702545008636793281) (9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521) := rfl
  have hBridge2 : q11EdgeS000G000082F01LogP5 = N3.frac (115706421776108627101354600821557717117062598737013533670363405502834754752077030721543755646713360770402849) (2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601) := rfl
  have hBridge3 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hInt4 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge8 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge10 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge9.trans hBridge8
  have hInt11 : (2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115706421776108627101354600821557717117062598737013533670363405502834754752077030721543755646713360770402849 : Int) * (2586255889391492158369 : Int) * (9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521 : Int) = (299246414758876933142865965153708564846659299664112386744514743957575614860327905571063873455415319113242090177702545008636793281 : Int) * 2092581835182460248570256558962264108896820012408350288135774210744262108651475477307586894038435577435728825173855504173601 * 4614625803866070026965921 := rfl
  have hBridge15 : (q11EdgeS000G000082F01LogP5 * (q11EdgeS000G000082F01LogY ^ 2)) = N3.frac (299246414758876933142865965153708564846659299664112386744514743957575614860327905571063873455415319113242090177702545008636793281) (9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299246414758876933142865965153708564846659299664112386744514743957575614860327905571063873455415319113242090177702545008636793281 : Int) * 9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521 = (299246414758876933142865965153708564846659299664112386744514743957575614860327905571063873455415319113242090177702545008636793281 : Int) * 9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521 := rfl
  have hBridge19 : (q11EdgeS000G000082F01LogP5 * (q11EdgeS000G000082F01LogY ^ 2)) = q11EdgeS000G000082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01LogY ^ 2) 5 q11EdgeS000G000082F01LogP5 q11EdgeS000G000082F01LogP6 q11EdgeS000G000082F01LogP5_exact hBridge19
def q11EdgeS000G000082F01LogPositive : QI := ⟨((2996424630353 : Rat) / 1099511627776), ((2996424630355 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082F01LogPositive_exact : logPos q11EdgeS000G000082F01LogArgument q11EdgeS000G000082F01LogK = q11EdgeS000G000082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082F01LogArgument q11EdgeS000G000082F01LogK q11EdgeS000G000082F01LogDown q11EdgeS000G000082F01LogUp q11EdgeS000G000082F01LogY q11EdgeS000G000082F01LogH0 q11EdgeS000G000082F01LogP6 q11EdgeS000G000082F01LogPositive
    q11EdgeS000G000082F01LogDown_exact q11EdgeS000G000082F01LogUp_exact q11EdgeS000G000082F01LogY_exact q11EdgeS000G000082F01LogH0_exact q11EdgeS000G000082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F01LogDown = N3.frac (1048656383313) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082F01LogUp = N3.frac (524328191657) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082F01LogY = N3.frac (-50855244463) (2148168011089) := rfl
  have hBridge7 : q11EdgeS000G000082F01LogH0 = N3.frac (7252151078301354689750744086313558885916119103175919728367316541074193816139033202091311820168756922988212713227422360283479788) (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465) := rfl
  have hBridge8 : q11EdgeS000G000082F01LogP6 = N3.frac (299246414758876933142865965153708564846659299664112386744514743957575614860327905571063873455415319113242090177702545008636793281) (9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048656383313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048656383312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148168011089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2148168011088 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50855244463 : Int) * 1 < (0 : Int) * 2148168011089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50855244462 rfl
  have hBridge16 : q11EdgeS000G000082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082F01LogY) = N3.frac (50855244463) (2148168011089) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50855244463) (2148168011089))
  have hInt18 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50855244463 : Int) * (7252151078301354689750744086313558885916119103175919728367316541074193816139033202091311820168756922988212713227422360283479788 : Int) * (15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 : Int) = (-368809915969624447531345611045627609614810164704235717480984438555631707140393408288827345463043627233389221998625077847568826599059413844 : Int) * 2148168011089 * 7250796058907224761295938976804245137327481342994933748390457640228868206477362528870788587843179275814800379227409321961527465 := rfl
  have hBridge22 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0) = N3.frac (-368809915969624447531345611045627609614810164704235717480984438555631707140393408288827345463043627233389221998625077847568826599059413844) (15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-368809915969624447531345611045627609614810164704235717480984438555631707140393408288827345463043627233389221998625077847568826599059413844 : Int) * (15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 : Int) = (-737619831939248895062691222091255219229620329408471434961968877111263414280786816577654690926087254466778443997250155695137653198118827688 : Int) * 1 * 15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) = N3.frac (-737619831939248895062691222091255219229620329408471434961968877111263414280786816577654690926087254466778443997250155695137653198118827688) (15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20743746018481414629195571289144921228151839233537175749144583036479420830065307213104202276098164353925693932601162928822893983694436147785040247941320936516369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50855244463 : Int) * (299246414758876933142865965153708564846659299664112386744514743957575614860327905571063873455415319113242090177702545008636793281 : Int) * (20743746018481414629195571289144921228151839233537175749144583036479420830065307213104202276098164353925693932601162928822893983694436147785040247941320936516369 : Int) = (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103 : Int) * 2148168011089 * 9656482133334396682498969576361740606822416889406878262087373980150775341674095996812238040715277725221667596583735978892640479587232409030494851521 := rfl
  have hBridge32 : ((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) = N3.frac (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103) (20743746018481414629195571289144921228151839233537175749144583036479420830065307213104202276098164353925693932601162928822893983694436147785040247941320936516369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2148168011089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50855244463 : Int) * (-50855244463 : Int) * (4614625803866070026965921 : Int) = (2586255889391492158369 : Int) * 2148168011089 * 2148168011089 := rfl
  have hBridge37 : (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) = N3.frac (2586255889391492158369) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082F01LogY ^ 2) = (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogY) := pow_two q11EdgeS000G000082F01LogY
  have hBridge39 : (q11EdgeS000G000082F01LogY ^ 2) = N3.frac (2586255889391492158369) (4614625803866070026965921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4614625803866070026965921 - (2586255889391492158369 : Int) * 1) * (4614625803866070026965921 : Int) = (4612039547976678534807552 : Int) * 1 * 4614625803866070026965921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2)) = N3.frac (4612039547976678534807552) (4614625803866070026965921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20743746018481414629195571289144921228151839233537175749144583036479420830065307213104202276098164353925693932601162928822893983694436147785040247941320936516369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4614625803866070026965921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20732120236112800301557583239455275046550462281235376636439009629958298729454298129355823163547440827959221611075521596666587971116726577825554538391779229564928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4612039547976678534807552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103 : Int) * 4614625803866070026965921 * (20732120236112800301557583239455275046550462281235376636439009629958298729454298129355823163547440827959221611075521596666587971116726577825554538391779229564928 : Int) = (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103 : Int) * 20743746018481414629195571289144921228151839233537175749144583036479420830065307213104202276098164353925693932601162928822893983694436147785040247941320936516369 * (4612039547976678534807552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))) = N3.frac (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103) (20732120236112800301557583239455275046550462281235376636439009629958298729454298129355823163547440827959221611075521596666587971116726577825554538391779229564928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20732120236112800301557583239455275046550462281235376636439009629958298729454298129355823163547440827959221611075521596666587971116726577825554538391779229564928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10366060118056400150778791619727637523275231140617688318219504814979149364727149064677911581773720413979610805537760798333293985558363288912777269195889614782464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103 : Int) * (10366060118056400150778791619727637523275231140617688318219504814979149364727149064677911581773720413979610805537760798333293985558363288912777269195889614782464 : Int) = (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103 : Int) * 1 * 20732120236112800301557583239455275046550462281235376636439009629958298729454298129355823163547440827959221611075521596666587971116726577825554538391779229564928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2)))) = N3.frac (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103) (10366060118056400150778791619727637523275231140617688318219504814979149364727149064677911581773720413979610805537760798333293985558363288912777269195889614782464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G000082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G000082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G000082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((524328191657 : Int) * 1099511627776 - (1048656383313 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G000082F01LogUp - q11EdgeS000G000082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048656383313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048656383313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048656383313 : Int) = (1 : Int) * 1099511627776 * (1048656383313 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082F01LogUp - q11EdgeS000G000082F01LogDown) / q11EdgeS000G000082F01LogDown) = N3.frac (1) (1048656383313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10366060118056400150778791619727637523275231140617688318219504814979149364727149064677911581773720413979610805537760798333293985558363288912777269195889614782464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-737619831939248895062691222091255219229620329408471434961968877111263414280786816577654690926087254466778443997250155695137653198118827688 : Int) * 10366060118056400150778791619727637523275231140617688318219504814979149364727149064677911581773720413979610805537760798333293985558363288912777269195889614782464 - (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103 : Int) * 15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385) * (155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960 : Int) = (-7363488823107634334013129412376728687349283667950834461538556476259388152726798992781040586437520823477697853765313232326922131158060862710186311031440574331393 : Int) * 15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 * 10366060118056400150778791619727637523275231140617688318219504814979149364727149064677911581773720413979610805537760798333293985558363288912777269195889614782464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))))) = N3.frac (-7363488823107634334013129412376728687349283667950834461538556476259388152726798992781040586437520823477697853765313232326922131158060862710186311031440574331393) (155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7363488823107634334013129412376728687349283667950834461538556476259388152726798992781040586437520823477697853765313232326922131158060862710186311031440574331393 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960) * (14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 : Int) = (40411837753070222931693973098185890767446602032117399493136492332898614810344634940206816560114996159184028347082145110186962955369044094371127622126006572896526707756788682703 : Int) * 155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))))) + ((q11EdgeS000G000082F01LogK : Rat) * L2.lo)) = N3.frac (40411837753070222931693973098185890767446602032117399493136492332898614810344634940206816560114996159184028347082145110186962955369044094371127622126006572896526707756788682703) (14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10366060118056400150778791619727637523275231140617688318219504814979149364727149064677911581773720413979610805537760798333293985558363288912777269195889614782464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14135536524622363841971079481446778440829860646296847706662961111335203679173385088197152156964164200881287462096946543181764525761404484881059912539849474703360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-737619831939248895062691222091255219229620329408471434961968877111263414280786816577654690926087254466778443997250155695137653198118827688 : Int) * 10366060118056400150778791619727637523275231140617688318219504814979149364727149064677911581773720413979610805537760798333293985558363288912777269195889614782464 + (15218249577238977634312155562334288436333746793290809215798698028270359994529511238157232903562842584699082876488154038111484568681650853103 : Int) * 15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385) * (14135536524622363841971079481446778440829860646296847706662961111335203679173385088197152156964164200881287462096946543181764525761404484881059912539849474703360 : Int) = (-669408074827966757596052902278141759847265363734618709858958552041878534204803459266629980600148680575725533332584359525995422260310567415167433997362822612573 : Int) * 15575928148674692698245790017934288981944775269443181452883252943996952129869982450546777261818081389161543090554506833592192502665498059385 * 10366060118056400150778791619727637523275231140617688318219504814979149364727149064677911581773720413979610805537760798333293985558363288912777269195889614782464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))))) = N3.frac (-669408074827966757596052902278141759847265363734618709858958552041878534204803459266629980600148680575725533332584359525995422260310567415167433997362822612573) (14135536524622363841971079481446778440829860646296847706662961111335203679173385088197152156964164200881287462096946543181764525761404484881059912539849474703360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14135536524622363841971079481446778440829860646296847706662961111335203679173385088197152156964164200881287462096946543181764525761404484881059912539849474703360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048656383313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-669408074827966757596052902278141759847265363734618709858958552041878534204803459266629980600148680575725533332584359525995422260310567415167433997362822612573 : Int) * 1048656383313 + (1 : Int) * 14135536524622363841971079481446778440829860646296847706662961111335203679173385088197152156964164200881287462096946543181764525761404484881059912539849474703360) * (155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960 : Int) = (-7363488822959358020891029288646184378559243483231946226365046397721237052937305298652444119454958079507244911668070729094905908248213928701296449381309919184383 : Int) * 14135536524622363841971079481446778440829860646296847706662961111335203679173385088197152156964164200881287462096946543181764525761404484881059912539849474703360 * 1048656383313 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))))) + ((q11EdgeS000G000082F01LogUp - q11EdgeS000G000082F01LogDown) / q11EdgeS000G000082F01LogDown)) = N3.frac (-7363488822959358020891029288646184378559243483231946226365046397721237052937305298652444119454958079507244911668070729094905908248213928701296449381309919184383) (155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7363488822959358020891029288646184378559243483231946226365046397721237052937305298652444119454958079507244911668070729094905908248213928701296449381309919184383 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960) * (14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 : Int) = (40411837753084363662908883961186181477689518871898449840137570361289042628536417317738568710542451268575348350305913890711292414677869833460033671929133141927457859733541285937 : Int) * 155490901770846002261681874295914562849128467109265324773292572224687240470907235970168673726605806209694162083066411974999409783375449333691659037938344221736960 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))))) + ((q11EdgeS000G000082F01LogUp - q11EdgeS000G000082F01LogDown) / q11EdgeS000G000082F01LogDown)) + ((q11EdgeS000G000082F01LogK : Rat) * L2.hi)) = N3.frac (40411837753084363662908883961186181477689518871898449840137570361289042628536417317738568710542451268575348350305913890711292414677869833460033671929133141927457859733541285937) (14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996424630353 : Int) * 14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 ≤ (40411837753070222931693973098185890767446602032117399493136492332898614810344634940206816560114996159184028347082145110186962955369044094371127622126006572896526707756788682703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1256018803036706465490698735021778145362175312320949188090186327493063539587879369572299547713130622471603025737115528214644415068442148079992249186138574324970033230305558528 rfl
  have hInt115 : (40411837753070222931693973098185890767446602032117399493136492332898614810344634940206816560114996159184028347082145110186962955369044094371127622126006572896526707756788682703 : Int) * 1099511627776 < ((2996424630353 : Int)+1) * 14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13572749142333586413774311554734478229867514010080605374792482379847867444042037390888427545659768071537621110907859368693105693972337855819740248786191921675029966769694441471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))))) + ((q11EdgeS000G000082F01LogK : Rat) * L2.lo))) = N3.frac (2996424630353) 1099511627776 := root129_rdn_cert (2996424630353 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996424630355 : Int)-1) * 14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 < (40411837753084363662908883961186181477689518871898449840137570361289042628536417317738568710542451268575348350305913890711292414677869833460033671929133141927457859733541285937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1975149253715950646420258425666172651996944460084337647555549257230959422646138650991153982358633238337958336848111206863838574797024146350078000566949881271064925491127386111 rfl
  have hInt119 : (40411837753084363662908883961186181477689518871898449840137570361289042628536417317738568710542451268575348350305913890711292414677869833460033671929133141927457859733541285937 : Int) * 1099511627776 ≤ (2996424630355 : Int) * 14828767945370292879265010289756256375229689322401554562882668707340930983629916760460727093372898694009224136644974896907750109040780003899732497972330496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12853618691654342232844751864090083723232744862317216915327119450109971560983778109469573111014265455671265799796863690043911534243755857549654497405380614728935074508872613888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))))) + ((q11EdgeS000G000082F01LogUp - q11EdgeS000G000082F01LogDown) / q11EdgeS000G000082F01LogDown)) + ((q11EdgeS000G000082F01LogK : Rat) * L2.hi))) = N3.frac (2996424630355) 1099511627776 := root129_rup_cert (2996424630355 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082F01LogPositive.lo = N3.frac (2996424630353) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G000082F01LogPositive.hi = N3.frac (2996424630355) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996424630353 : Int) * 1099511627776 = (2996424630353 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))))) + ((q11EdgeS000G000082F01LogK : Rat) * L2.lo))) = q11EdgeS000G000082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996424630355 : Int) * 1099511627776 = (2996424630355 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082F01LogY * q11EdgeS000G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F01LogY) * q11EdgeS000G000082F01LogP6) / ((1 : Rat) - (q11EdgeS000G000082F01LogY ^ 2))))) + ((q11EdgeS000G000082F01LogUp - q11EdgeS000G000082F01LogDown) / q11EdgeS000G000082F01LogDown)) + ((q11EdgeS000G000082F01LogK : Rat) * L2.hi))) = q11EdgeS000G000082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082F01LogValue : QI := ⟨((2996424630353 : Rat) / 1099511627776), ((2996424630355 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082F01LogValue_exact : logI q11EdgeS000G000082F01LogArgument = q11EdgeS000G000082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082F01LogArgument q11EdgeS000G000082F01LogK q11EdgeS000G000082F01LogPositive q11EdgeS000G000082F01LogValue q11EdgeS000G000082F01LogK_exact q11EdgeS000G000082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F01LogArgument = N3.frac (610398531287338553691720164409434017382201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (610398531287338553691720164409434017382201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610398531287338553691720164409434017382200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F01LogPositive.lo = N3.frac (2996424630353) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G000082F01LogPositive.hi = N3.frac (2996424630355) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G000082F01LogValue.lo = N3.frac (2996424630353) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G000082F01LogValue.hi = N3.frac (2996424630355) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996424630353 : Int) * 1099511627776 = (2996424630353 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G000082F01LogPositive.lo = q11EdgeS000G000082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996424630355 : Int) * 1099511627776 = (2996424630355 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G000082F01LogPositive.hi = q11EdgeS000G000082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082F01AtanMagnitude : Rat := ((781280039702589320149 : Rat) / 175640710000000000)
def q11EdgeS000G000082F01AtanReduced : Rat := ((175640710000000000 : Rat) / 781280039702589320149)
def q11EdgeS000G000082F01AtanRatio : Rat := ((175640710000000000 : Rat) / 781280039702589320149)
def q11EdgeS000G000082F01AtanDown : Rat := ((247182819 : Rat) / 1099511627776)
def q11EdgeS000G000082F01AtanUp : Rat := ((61795705 : Rat) / 274877906944)
def q11EdgeS000G000082F01AtanIndex : Nat := 0
theorem q11EdgeS000G000082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082F01AtanArgument = q11EdgeS000G000082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082F01AtanArgument = N3.frac (781280039702589320149) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (781280039702589320149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781280039702589320149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082F01AtanMagnitude = N3.frac (781280039702589320149) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781280039702589320149 : Int) * 175640710000000000 = (781280039702589320149 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082F01AtanArgument = q11EdgeS000G000082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082F01AtanMagnitude = q11EdgeS000G000082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G000082F01AtanMagnitude = N3.frac (781280039702589320149) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (781280039702589320149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781104398992589320148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (781280039702589320149 : Int) = (175640710000000000 : Int) * 1 * (781280039702589320149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082F01AtanMagnitude) = N3.frac (175640710000000000) (781280039702589320149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082F01AtanReduced = N3.frac (175640710000000000) (781280039702589320149) := rfl
  have hInt14 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 781280039702589320149 = (175640710000000000 : Int) * 781280039702589320149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082F01AtanMagnitude) = q11EdgeS000G000082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082F01AtanIndex_exact : atIdx q11EdgeS000G000082F01AtanReduced = q11EdgeS000G000082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G000082F01AtanReduced = N3.frac (175640710000000000) (781280039702589320149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (781280039702589320149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781280039702589320148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 781280039702589320149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 779874914022589320148 rfl
  have hBridge13 : q11EdgeS000G000082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082F01AtanIndex]
theorem q11EdgeS000G000082F01AtanRatio_exact : (q11EdgeS000G000082F01AtanReduced - (q11EdgeS000G000082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082F01AtanReduced * ((q11EdgeS000G000082F01AtanIndex : Rat) / 4)) = q11EdgeS000G000082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G000082F01AtanReduced = N3.frac (175640710000000000) (781280039702589320149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 781280039702589320149) * (781280039702589320149 : Int) = (175640710000000000 : Int) * 781280039702589320149 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082F01AtanReduced - ((q11EdgeS000G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (781280039702589320149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 781280039702589320149 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082F01AtanReduced * ((q11EdgeS000G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082F01AtanReduced * ((q11EdgeS000G000082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (781280039702589320149 : Int) = (175640710000000000 : Int) * 781280039702589320149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F01AtanReduced - ((q11EdgeS000G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F01AtanReduced * ((q11EdgeS000G000082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (781280039702589320149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082F01AtanRatio = N3.frac (175640710000000000) (781280039702589320149) := rfl
  have hInt35 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (781280039702589320149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 781280039702589320149 = (175640710000000000 : Int) * 781280039702589320149 := rfl
  have hBridge38 : ((q11EdgeS000G000082F01AtanReduced - ((q11EdgeS000G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F01AtanReduced * ((q11EdgeS000G000082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082F01AtanDown_exact : rdn q11EdgeS000G000082F01AtanRatio = q11EdgeS000G000082F01AtanDown := by
  have hBridge1 : q11EdgeS000G000082F01AtanRatio = N3.frac (175640710000000000) (781280039702589320149) := rfl
  have hInt2 : 0 < (781280039702589320149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (247182819 : Int) * 781280039702589320149 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313714411206276679969 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((247182819 : Int)+1) * 781280039702589320149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467565628496312640179 rfl
  have hBridge5 : (rdn q11EdgeS000G000082F01AtanRatio) = N3.frac (247182819) 1099511627776 := root129_rdn_cert (247182819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (247182819 : Int) * 1099511627776 = (247182819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082F01AtanRatio) = q11EdgeS000G000082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082F01AtanUp_exact : rup q11EdgeS000G000082F01AtanRatio = q11EdgeS000G000082F01AtanUp := by
  have hBridge1 : q11EdgeS000G000082F01AtanRatio = N3.frac (175640710000000000) (781280039702589320149) := rfl
  have hInt2 : 0 < (781280039702589320149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((247182820 : Int)-1) * 781280039702589320149 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313714411206276679968 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (247182820 : Int) * 781280039702589320149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 467565628496312640180 rfl
  have hBridge5 : (rup q11EdgeS000G000082F01AtanRatio) = N3.frac (247182820) 1099511627776 := root129_rup_cert (247182820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F01AtanUp = N3.frac (61795705) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (247182820 : Int) * 274877906944 = (61795705 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082F01AtanRatio) = q11EdgeS000G000082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082F01AtanH0 : Rat := ((994166186315009239387631511660007611698509364950586156940702246759306042106990950213790717461228784536671419992713425758757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G000082F01AtanH1 : Rat := ((822354983892362046036669866413301162729145908510611422654440873104827033476797364429322293482946569 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G000082F01AtanH2 : Rat := ((136047219076612103694418609471328194284687369684512545161543715778562649877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G000082F01AtanH3 : Rat := ((16076517378687466535211392346923078179025678107575 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G000082F01AtanH4 : Rat := ((13298183465866806842687087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G000082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F01AtanP1 : Rat := ((61099346008786761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G000082F01AtanP2 : Rat := ((3733130082701446701193819168871121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G000082F01AtanP3 : Rat := ((228091806618786428515407616977917555100955180029081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G000082F01AtanP4 : Rat := ((13936260214370510286784650778177730606551829309465534119653507796641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G000082F01AtanP5 : Rat := ((851496384906312567946297044723068596680811820274131702506583759027406872606721069801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G000082F01AtanP6 : Rat := ((52025872246621864399635088480152615337323287913458674491742578123244608409231389208614155180005704561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G000082F01AtanH6_exact : hsum (-q11EdgeS000G000082F01AtanDown ^ 2) 6 0 = q11EdgeS000G000082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge8 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (-61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082F01AtanH5_exact : hsum (-q11EdgeS000G000082F01AtanDown ^ 2) 5 1 = q11EdgeS000G000082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge8 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (-61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-61099346008786761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH6)) = q11EdgeS000G000082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F01AtanDown ^ 2) 5 0 q11EdgeS000G000082F01AtanH6 q11EdgeS000G000082F01AtanH5 q11EdgeS000G000082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b59abaa2d7d2824e : q11EdgeS000G000082F01AtanH4 = N3.frac (13298183465866806842687087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanH4_exact : hsum (-q11EdgeS000G000082F01AtanDown ^ 2) 4 2 = q11EdgeS000G000082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge8 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (-61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F01AtanH4 = N3.frac (13298183465866806842687087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b59abaa2d7d2824e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-61099346008786761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-61099346008786761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH5) = N3.frac (-61099346008786761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-61099346008786761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298183465866806842687087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH5)) = N3.frac (13298183465866806842687087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298183465866806842687087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298183465866806842687087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH5)) = q11EdgeS000G000082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F01AtanDown ^ 2) 4 1 q11EdgeS000G000082F01AtanH5 q11EdgeS000G000082F01AtanH4 q11EdgeS000G000082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3692b87f9804072 : q11EdgeS000G000082F01AtanH3 = N3.frac (16076517378687466535211392346923078179025678107575) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanH3_exact : hsum (-q11EdgeS000G000082F01AtanDown ^ 2) 3 3 = q11EdgeS000G000082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge8 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (-61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F01AtanH3 = N3.frac (16076517378687466535211392346923078179025678107575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3692b87f9804072
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F01AtanH4 = N3.frac (13298183465866806842687087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b59abaa2d7d2824e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-61099346008786761 : Int) * (13298183465866806842687087 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-90278923652147020116136576433884225695023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH4) = N3.frac (-90278923652147020116136576433884225695023) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-90278923652147020116136576433884225695023 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076517378687466535211392346923078179025678107575 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH4)) = N3.frac (16076517378687466535211392346923078179025678107575) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076517378687466535211392346923078179025678107575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076517378687466535211392346923078179025678107575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH4)) = q11EdgeS000G000082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F01AtanDown ^ 2) 3 2 q11EdgeS000G000082F01AtanH4 q11EdgeS000G000082F01AtanH3 q11EdgeS000G000082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2250ad8e4762fe10 : q11EdgeS000G000082F01AtanH2 = N3.frac (136047219076612103694418609471328194284687369684512545161543715778562649877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanH2_exact : hsum (-q11EdgeS000G000082F01AtanDown ^ 2) 2 4 = q11EdgeS000G000082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge8 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (-61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F01AtanH2 = N3.frac (136047219076612103694418609471328194284687369684512545161543715778562649877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2250ad8e4762fe10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F01AtanH3 = N3.frac (16076517378687466535211392346923078179025678107575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3692b87f9804072
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-61099346008786761 : Int) * (16076517378687466535211392346923078179025678107575 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-982264697936699059617175306286805778074982022922763992344193814575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH3) = N3.frac (-982264697936699059617175306286805778074982022922763992344193814575) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-982264697936699059617175306286805778074982022922763992344193814575 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047219076612103694418609471328194284687369684512545161543715778562649877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH3)) = N3.frac (136047219076612103694418609471328194284687369684512545161543715778562649877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047219076612103694418609471328194284687369684512545161543715778562649877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047219076612103694418609471328194284687369684512545161543715778562649877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH3)) = q11EdgeS000G000082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F01AtanDown ^ 2) 2 3 q11EdgeS000G000082F01AtanH3 q11EdgeS000G000082F01AtanH2 q11EdgeS000G000082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_476bf3805af2bc48 : q11EdgeS000G000082F01AtanH1 = N3.frac (822354983892362046036669866413301162729145908510611422654440873104827033476797364429322293482946569) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanH1_exact : hsum (-q11EdgeS000G000082F01AtanDown ^ 2) 1 5 = q11EdgeS000G000082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge8 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (-61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F01AtanH1 = N3.frac (822354983892362046036669866413301162729145908510611422654440873104827033476797364429322293482946569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_476bf3805af2bc48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F01AtanH2 = N3.frac (136047219076612103694418609471328194284687369684512545161543715778562649877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2250ad8e4762fe10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-61099346008786761 : Int) * (136047219076612103694418609471328194284687369684512545161543715778562649877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-8312396111895137830153992133797631777532233297925056715302242520316249749109839369995878397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH2) = N3.frac (-8312396111895137830153992133797631777532233297925056715302242520316249749109839369995878397) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-8312396111895137830153992133797631777532233297925056715302242520316249749109839369995878397 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354983892362046036669866413301162729145908510611422654440873104827033476797364429322293482946569 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH2)) = N3.frac (822354983892362046036669866413301162729145908510611422654440873104827033476797364429322293482946569) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354983892362046036669866413301162729145908510611422654440873104827033476797364429322293482946569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354983892362046036669866413301162729145908510611422654440873104827033476797364429322293482946569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH2)) = q11EdgeS000G000082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F01AtanDown ^ 2) 1 4 q11EdgeS000G000082F01AtanH2 q11EdgeS000G000082F01AtanH1 q11EdgeS000G000082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a1fbac1d4e3f2a88 : q11EdgeS000G000082F01AtanH0 = N3.frac (994166186315009239387631511660007611698509364950586156940702246759306042106990950213790717461228784536671419992713425758757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanH0_exact : hsum (-q11EdgeS000G000082F01AtanDown ^ 2) 0 6 = q11EdgeS000G000082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge8 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (-61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F01AtanH0 = N3.frac (994166186315009239387631511660007611698509364950586156940702246759306042106990950213790717461228784536671419992713425758757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1fbac1d4e3f2a88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F01AtanH1 = N3.frac (822354983892362046036669866413301162729145908510611422654440873104827033476797364429322293482946569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_476bf3805af2bc48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-61099346008786761 : Int) * (822354983892362046036669866413301162729145908510611422654440873104827033476797364429322293482946569 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-16748450567629897369561151959918427365288664895499101605508843292369492909718622743551624280566151301216794359191003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH1) = N3.frac (-16748450567629897369561151959918427365288664895499101605508843292369492909718622743551624280566151301216794359191003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-16748450567629897369561151959918427365288664895499101605508843292369492909718622743551624280566151301216794359191003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994166186315009239387631511660007611698509364950586156940702246759306042106990950213790717461228784536671419992713425758757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH1)) = N3.frac (994166186315009239387631511660007611698509364950586156940702246759306042106990950213790717461228784536671419992713425758757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994166186315009239387631511660007611698509364950586156940702246759306042106990950213790717461228784536671419992713425758757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994166186315009239387631511660007611698509364950586156940702246759306042106990950213790717461228784536671419992713425758757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F01AtanDown ^ 2)) * q11EdgeS000G000082F01AtanH1)) = q11EdgeS000G000082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F01AtanDown ^ 2) 0 5 q11EdgeS000G000082F01AtanH1 q11EdgeS000G000082F01AtanH0 q11EdgeS000G000082F01AtanH1_exact hBridge33
theorem q11EdgeS000G000082F01AtanP0_exact : (q11EdgeS000G000082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_28d67465cbf5897d : q11EdgeS000G000082F01AtanP1 = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanP1_exact : (q11EdgeS000G000082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G000082F01AtanP1 = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28d67465cbf5897d
  have hBridge2 : q11EdgeS000G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge10 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (61099346008786761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F01AtanP0 * (q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61099346008786761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (61099346008786761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F01AtanP0 * (q11EdgeS000G000082F01AtanDown ^ 2)) = q11EdgeS000G000082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01AtanDown ^ 2) 0 q11EdgeS000G000082F01AtanP0 q11EdgeS000G000082F01AtanP1 q11EdgeS000G000082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_868cc631077fc597 : q11EdgeS000G000082F01AtanP2 = N3.frac (3733130082701446701193819168871121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanP2_exact : (q11EdgeS000G000082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G000082F01AtanP2 = N3.frac (3733130082701446701193819168871121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_868cc631077fc597
  have hBridge2 : q11EdgeS000G000082F01AtanP1 = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28d67465cbf5897d
  have hBridge3 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge10 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61099346008786761 : Int) * (61099346008786761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3733130082701446701193819168871121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F01AtanP1 * (q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (3733130082701446701193819168871121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3733130082701446701193819168871121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3733130082701446701193819168871121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F01AtanP1 * (q11EdgeS000G000082F01AtanDown ^ 2)) = q11EdgeS000G000082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01AtanDown ^ 2) 1 q11EdgeS000G000082F01AtanP1 q11EdgeS000G000082F01AtanP2 q11EdgeS000G000082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce7102eb87e36be1 : q11EdgeS000G000082F01AtanP3 = N3.frac (228091806618786428515407616977917555100955180029081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanP3_exact : (q11EdgeS000G000082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G000082F01AtanP3 = N3.frac (228091806618786428515407616977917555100955180029081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce7102eb87e36be1
  have hBridge2 : q11EdgeS000G000082F01AtanP2 = N3.frac (3733130082701446701193819168871121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_868cc631077fc597
  have hBridge3 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge10 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3733130082701446701193819168871121 : Int) * (61099346008786761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (228091806618786428515407616977917555100955180029081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F01AtanP2 * (q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (228091806618786428515407616977917555100955180029081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228091806618786428515407616977917555100955180029081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (228091806618786428515407616977917555100955180029081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F01AtanP2 * (q11EdgeS000G000082F01AtanDown ^ 2)) = q11EdgeS000G000082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01AtanDown ^ 2) 2 q11EdgeS000G000082F01AtanP2 q11EdgeS000G000082F01AtanP3 q11EdgeS000G000082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b76c0d78031b0d1 : q11EdgeS000G000082F01AtanP4 = N3.frac (13936260214370510286784650778177730606551829309465534119653507796641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanP4_exact : (q11EdgeS000G000082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G000082F01AtanP4 = N3.frac (13936260214370510286784650778177730606551829309465534119653507796641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b76c0d78031b0d1
  have hBridge2 : q11EdgeS000G000082F01AtanP3 = N3.frac (228091806618786428515407616977917555100955180029081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce7102eb87e36be1
  have hBridge3 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge10 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228091806618786428515407616977917555100955180029081 : Int) * (61099346008786761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13936260214370510286784650778177730606551829309465534119653507796641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F01AtanP3 * (q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (13936260214370510286784650778177730606551829309465534119653507796641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13936260214370510286784650778177730606551829309465534119653507796641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13936260214370510286784650778177730606551829309465534119653507796641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F01AtanP3 * (q11EdgeS000G000082F01AtanDown ^ 2)) = q11EdgeS000G000082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01AtanDown ^ 2) 3 q11EdgeS000G000082F01AtanP3 q11EdgeS000G000082F01AtanP4 q11EdgeS000G000082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_439600b2a84aa2e6 : q11EdgeS000G000082F01AtanP5 = N3.frac (851496384906312567946297044723068596680811820274131702506583759027406872606721069801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanP5_exact : (q11EdgeS000G000082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G000082F01AtanP5 = N3.frac (851496384906312567946297044723068596680811820274131702506583759027406872606721069801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_439600b2a84aa2e6
  have hBridge2 : q11EdgeS000G000082F01AtanP4 = N3.frac (13936260214370510286784650778177730606551829309465534119653507796641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b76c0d78031b0d1
  have hBridge3 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge10 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13936260214370510286784650778177730606551829309465534119653507796641 : Int) * (61099346008786761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (851496384906312567946297044723068596680811820274131702506583759027406872606721069801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F01AtanP4 * (q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (851496384906312567946297044723068596680811820274131702506583759027406872606721069801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (851496384906312567946297044723068596680811820274131702506583759027406872606721069801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (851496384906312567946297044723068596680811820274131702506583759027406872606721069801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F01AtanP4 * (q11EdgeS000G000082F01AtanDown ^ 2)) = q11EdgeS000G000082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01AtanDown ^ 2) 4 q11EdgeS000G000082F01AtanP4 q11EdgeS000G000082F01AtanP5 q11EdgeS000G000082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_087120590382eb97 : q11EdgeS000G000082F01AtanP6 = N3.frac (52025872246621864399635088480152615337323287913458674491742578123244608409231389208614155180005704561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanP6_exact : (q11EdgeS000G000082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G000082F01AtanP6 = N3.frac (52025872246621864399635088480152615337323287913458674491742578123244608409231389208614155180005704561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_087120590382eb97
  have hBridge2 : q11EdgeS000G000082F01AtanP5 = N3.frac (851496384906312567946297044723068596680811820274131702506583759027406872606721069801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_439600b2a84aa2e6
  have hBridge3 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247182819 : Int) * (247182819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61099346008786761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F01AtanDown ^ 2) = (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanDown) := pow_two q11EdgeS000G000082F01AtanDown
  have hBridge10 : (q11EdgeS000G000082F01AtanDown ^ 2) = N3.frac (61099346008786761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (851496384906312567946297044723068596680811820274131702506583759027406872606721069801 : Int) * (61099346008786761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (52025872246621864399635088480152615337323287913458674491742578123244608409231389208614155180005704561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F01AtanP5 * (q11EdgeS000G000082F01AtanDown ^ 2)) = N3.frac (52025872246621864399635088480152615337323287913458674491742578123244608409231389208614155180005704561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52025872246621864399635088480152615337323287913458674491742578123244608409231389208614155180005704561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (52025872246621864399635088480152615337323287913458674491742578123244608409231389208614155180005704561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F01AtanP5 * (q11EdgeS000G000082F01AtanDown ^ 2)) = q11EdgeS000G000082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F01AtanDown ^ 2) 5 q11EdgeS000G000082F01AtanP5 q11EdgeS000G000082F01AtanP6 q11EdgeS000G000082F01AtanP5_exact hBridge19
def q11EdgeS000G000082F01AtanSeries : QI := ⟨((297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Rat) / (385 * 2 ^ 520)), ((297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G000082F01AtanShifted : QI := ⟨((297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Rat) / (385 * 2 ^ 520)), ((297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G000082F01AtanPositive : QI := ⟨((39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821 : Rat) / (7343292236328125 * 2 ^ 520)), ((39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS000G000082F01AtanValue : QI := ⟨((863430821681 : Rat) / 549755813888), ((431715410841 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7e051ed27300c7df : q11EdgeS000G000082F01AtanSeries.lo = N3.frac (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50e6dc780538fbbd : q11EdgeS000G000082F01AtanSeries.hi = N3.frac (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanSeries_exact : atser q11EdgeS000G000082F01AtanRatio = q11EdgeS000G000082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082F01AtanRatio q11EdgeS000G000082F01AtanDown q11EdgeS000G000082F01AtanUp q11EdgeS000G000082F01AtanH0 q11EdgeS000G000082F01AtanP6 q11EdgeS000G000082F01AtanSeries
    q11EdgeS000G000082F01AtanDown_exact q11EdgeS000G000082F01AtanUp_exact q11EdgeS000G000082F01AtanH0_exact q11EdgeS000G000082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F01AtanDown = N3.frac (247182819) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082F01AtanUp = N3.frac (61795705) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G000082F01AtanH0 = N3.frac (994166186315009239387631511660007611698509364950586156940702246759306042106990950213790717461228784536671419992713425758757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1fbac1d4e3f2a88
  have hBridge7 : q11EdgeS000G000082F01AtanP6 = N3.frac (52025872246621864399635088480152615337323287913458674491742578123244608409231389208614155180005704561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_087120590382eb97
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (247182819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247182819 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (247182819 : Int) * (994166186315009239387631511660007611698509364950586156940702246759306042106990950213790717461228784536671419992713425758757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (245740800487823205802880590785352051021094922926385681974979197193598881971738722681333442218099054165718050470531864038196769195983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanH0) = N3.frac (245740800487823205802880590785352051021094922926385681974979197193598881971738722681333442218099054165718050470531864038196769195983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (247182819 : Int) * (52025872246621864399635088480152615337323287913458674491742578123244608409231389208614155180005704561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12859901762853855669337543741838549009302206220797343200872322682831331733144920407871425960697262489469137459 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanP6) = N3.frac (12859901762853855669337543741838549009302206220797343200872322682831331733144920407871425960697262489469137459) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12859901762853855669337543741838549009302206220797343200872322682831331733144920407871425960697262489469137459 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (989223212527219666872118749372196077638631247753641784682486360217794748703455415990109689284404806882241343 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanP6) / (13 : Rat)) = N3.frac (989223212527219666872118749372196077638631247753641784682486360217794748703455415990109689284404806882241343) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((245740800487823205802880590785352051021094922926385681974979197193598881971738722681333442218099054165718050470531864038196769195983 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (989223212527219666872118749372196077638631247753641784682486360217794748703455415990109689284404806882241343 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanH0) - ((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanP6) / (13 : Rat))) = N3.frac (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((245740800487823205802880590785352051021094922926385681974979197193598881971738722681333442218099054165718050470531864038196769195983 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (989223212527219666872118749372196077638631247753641784682486360217794748703455415990109689284404806882241343 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (297082398642496733997918800340331126000094912853111823150165658031171236446111768533418084571474265820473578975886909500927432583155444479006167741447408063 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanH0) + ((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanP6) / (13 : Rat))) = N3.frac (297082398642496733997918800340331126000094912853111823150165658031171236446111768533418084571474265820473578975886909500927432583155444479006167741447408063) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61795705 : Int) * 1099511627776 - (247182819 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G000082F01AtanUp - q11EdgeS000G000082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((297082398642496733997918800340331126000094912853111823150165658031171236446111768533418084571474265820473578975886909500927432583155444479006167741447408063 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanH0) + ((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F01AtanUp - q11EdgeS000G000082F01AtanDown)) = N3.frac (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082F01AtanSeries.lo = N3.frac (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e051ed27300c7df
  have hBridge52 : q11EdgeS000G000082F01AtanSeries.hi = N3.frac (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50e6dc780538fbbd
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanH0) - ((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanP6) / (13 : Rat))) = q11EdgeS000G000082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanH0) + ((q11EdgeS000G000082F01AtanDown * q11EdgeS000G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F01AtanUp - q11EdgeS000G000082F01AtanDown)) = q11EdgeS000G000082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c02e2c474e8952c0 : q11EdgeS000G000082F01AtanShifted.lo = N3.frac (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52cd124e23ec8361 : q11EdgeS000G000082F01AtanShifted.hi = N3.frac (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanShifted_exact : atanS q11EdgeS000G000082F01AtanReduced = q11EdgeS000G000082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082F01AtanReduced q11EdgeS000G000082F01AtanRatio q11EdgeS000G000082F01AtanIndex q11EdgeS000G000082F01AtanSeries q11EdgeS000G000082F01AtanShifted
    q11EdgeS000G000082F01AtanIndex_exact q11EdgeS000G000082F01AtanRatio_exact q11EdgeS000G000082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F01AtanSeries.lo = N3.frac (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e051ed27300c7df
  have hBridge5 : q11EdgeS000G000082F01AtanSeries.hi = N3.frac (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50e6dc780538fbbd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082F01AtanSeries.lo) = N3.frac (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082F01AtanSeries.hi) = N3.frac (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082F01AtanShifted.lo = N3.frac (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c02e2c474e8952c0
  have hBridge17 : q11EdgeS000G000082F01AtanShifted.hi = N3.frac (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52cd124e23ec8361
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082F01AtanSeries.lo) = q11EdgeS000G000082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082F01AtanSeries.hi) = q11EdgeS000G000082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e2de962bc2a9e614 : q11EdgeS000G000082F01AtanPositive.lo = N3.frac (39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_828cef7e61670ca0 : q11EdgeS000G000082F01AtanPositive.hi = N3.frac (39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F01AtanPositive_exact : atanP q11EdgeS000G000082F01AtanMagnitude = q11EdgeS000G000082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082F01AtanMagnitude q11EdgeS000G000082F01AtanReduced q11EdgeS000G000082F01AtanShifted q11EdgeS000G000082F01AtanPositive
    q11EdgeS000G000082F01AtanReduced_exact q11EdgeS000G000082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F01AtanMagnitude = N3.frac (781280039702589320149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (781280039702589320149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781104398992589320148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082F01AtanShifted.lo = N3.frac (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c02e2c474e8952c0
  have hBridge24 : q11EdgeS000G000082F01AtanShifted.hi = N3.frac (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52cd124e23ec8361
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (297082399844369925869575809422246059470463940566322108076179551111946665901879887979027848317792115499917987872420277982668982397902915115532157584369125823 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F01AtanShifted.hi) = N3.frac (39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (297082398642496733997918800340331126000094912091409949504206514539639799429520788751672023801170091614959081608184952999266762270770983730014466442121573953 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F01AtanShifted.lo) = N3.frac (39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082F01AtanPositive.lo = N3.frac (39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2de962bc2a9e614
  have hBridge46 : q11EdgeS000G000082F01AtanPositive.hi = N3.frac (39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_828cef7e61670ca0
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F01AtanShifted.hi) = q11EdgeS000G000082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F01AtanShifted.lo) = q11EdgeS000G000082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082F01AtanValue_exact : atanI q11EdgeS000G000082F01AtanArgument = q11EdgeS000G000082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082F01AtanArgument q11EdgeS000G000082F01AtanMagnitude q11EdgeS000G000082F01AtanPositive q11EdgeS000G000082F01AtanValue
    q11EdgeS000G000082F01AtanMagnitude_exact q11EdgeS000G000082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F01AtanArgument = N3.frac (781280039702589320149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (781280039702589320149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781280039702589320149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F01AtanPositive.lo = N3.frac (39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2de962bc2a9e614
  have hBridge10 : q11EdgeS000G000082F01AtanPositive.hi = N3.frac (39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_828cef7e61670ca0
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1726861643362 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24767777703656434339842135067815280100679794105622102237322501574715723405670343411386562080112735627972943972514556302227393555857651054959973757870641939146262809826820096 rfl
  have hInt13 : (39586424164379176768621887329235806870219943892971035319433045901151895815002124697361427640328103924158120113013206366305723406695257623080306613241523392013924334914141821 : Int) * 1099511627776 < ((1726861643362 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 437329977143858059259425597757233371388349648909496641698841959624506826645650661214617630796726382088883495267656244543579319545666471550655904567553260853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS000G000082F01AtanPositive.lo) = N3.frac (1726861643362) 1099511627776 := root129_rdn_cert (1726861643362 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1726861643364 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24767777842222979211772583658379866153382081436012478577937055236241173106427424044434037881373620151809491307545827130409414091939160093102035904846651406716909856564969471 rfl
  have hInt17 : (39586424164402100680641216872482221565657193048923312562669469479661421845027884016260457203059596271380504042464212022245761132522311308406811274889166954741654180003676547 : Int) * 1099511627776 ≤ (1726861643364 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 437329838577313187328977007192647318686062318519120301084288298099057125888570028167141829535841858252336160236385416361558783464157433408593757591543793283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS000G000082F01AtanPositive.hi) = N3.frac (1726861643364) 1099511627776 := root129_rup_cert (1726861643364 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082F01AtanValue.lo = N3.frac (863430821681) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G000082F01AtanValue.hi = N3.frac (431715410841) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726861643362 : Int) * 549755813888 = (863430821681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082F01AtanPositive.lo) = q11EdgeS000G000082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726861643364 : Int) * 274877906944 = (431715410841 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082F01AtanPositive.hi) = q11EdgeS000G000082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082F01 : EV := ⟨⟨((779500375577 : Rat) / 549755813888), ((1559000751159 : Rat) / 1099511627776)⟩, ⟨((2996424630353 : Rat) / 2199023255552), ((2996424630355 : Rat) / 2199023255552)⟩, ⟨((863430821681 : Rat) / 549755813888), ((431715410841 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G000082F01AtU_exact : edge q11EdgeS000G000082F01U q11EdgeS000G000082Y = q11EdgeS000G000082F01 := by
  refine q11Edge082_exact q11EdgeS000G000082F01U q11EdgeS000G000082Y q11EdgeS000G000082F01LogArgument q11EdgeS000G000082F01AtanArgument q11EdgeS000G000082F01LogValue q11EdgeS000G000082F01AtanValue q11EdgeS000G000082F01
    q11EdgeS000G000082F01LogArgument_exact q11EdgeS000G000082F01AtanArgument_exact q11EdgeS000G000082F01LogValue_exact q11EdgeS000G000082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F01U = N3.frac (781280039702589320149) (200000029413683005000) := rfl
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
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (781280039702589320149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781280039702589320149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082F01LogValue.lo = N3.frac (2996424630353) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G000082F01LogValue.hi = N3.frac (2996424630355) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996424630353 : Int) * (2199023255552 : Int) = (2996424630353 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.lo) = N3.frac (2996424630353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996424630355 : Int) * (2199023255552 : Int) = (2996424630355 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.hi) = N3.frac (2996424630355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082F01AtanValue.lo = N3.frac (863430821681) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G000082F01AtanValue.hi = N3.frac (431715410841) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996424630353 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797401374801 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.lo) - (1 : Rat)) = N3.frac (797401374801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (781280039702589320149 : Int) * (797401374801 : Int) * (439804715791772959429634293760000 : Int) = (622993777763424587046312530165349 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.lo) - (1 : Rat))) = N3.frac (622993777763424587046312530165349) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (863430821681 : Int) * (171798717106161312277200896 : Int) = (236958753993647239859375 : Int) * 40000005882736601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082F01AtanValue.lo) = N3.frac (236958753993647239859375) (171798717106161312277200896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((622993777763424587046312530165349 : Int) * 171798717106161312277200896 + (236958753993647239859375 : Int) * 439804715791772959429634293760000) * (439804715791772959429634293760000 : Int) = (623600392173648323980352530165349 : Int) * 439804715791772959429634293760000 * 171798717106161312277200896 := rfl
  have hBridge57 : ((q11EdgeS000G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F01AtanValue.lo)) = N3.frac (623600392173648323980352530165349) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996424630355 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797401374803 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.hi) - (1 : Rat)) = N3.frac (797401374803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (781280039702589320149 : Int) * (797401374803 : Int) * (439804715791772959429634293760000 : Int) = (622993777764987147125717708805647 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.hi) - (1 : Rat))) = N3.frac (622993777764987147125717708805647) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6607642965621588933738496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (431715410841 : Int) * (6607642965621588933738496 : Int) = (9113798230535449171875 : Int) * 40000005882736601 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082F01AtanValue.hi) = N3.frac (9113798230535449171875) (6607642965621588933738496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6607642965621588933738496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((622993777764987147125717708805647 : Int) * 6607642965621588933738496 + (9113798230535449171875 : Int) * 439804715791772959429634293760000) * (439804715791772959429634293760000 : Int) = (623600392175211586622597708805647 : Int) * 439804715791772959429634293760000 * 6607642965621588933738496 := rfl
  have hBridge77 : ((q11EdgeS000G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F01AtanValue.hi)) = N3.frac (623600392175211586622597708805647) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (439804715791772959429634293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1559000751154 : Int) * 439804715791772959429634293760000 ≤ (623600392173648323980352530165349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154509947986194505064726422093824 rfl
  have hInt80 : (623600392173648323980352530165349 : Int) * 1099511627776 < ((1559000751154 : Int)+1) * 439804715791772959429634293760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285294767805578454364907871666175 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F01AtanValue.lo))) = N3.frac (1559000751154) 1099511627776 := root129_rdn_cert (1559000751154 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439804715791772959429634293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1559000751159 : Int)-1) * 439804715791772959429634293760000 < (623600392175211586622597708805647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114116537235509777428149616771071 rfl
  have hInt84 : (623600392175211586622597708805647 : Int) * 1099511627776 ≤ (1559000751159 : Int) * 439804715791772959429634293760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325688178556263182001484676988928 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F01AtanValue.hi))) = N3.frac (1559000751159) 1099511627776 := root129_rup_cert (1559000751159 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082F01.g.lo = N3.frac (779500375577) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1559000751154 : Int) * 549755813888 = (779500375577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F01AtanValue.lo))) = q11EdgeS000G000082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082F01.g.hi = N3.frac (1559000751159) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1559000751159 : Int) * 1099511627776 = (1559000751159 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F01AtanValue.hi))) = q11EdgeS000G000082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082F01.l.lo = N3.frac (2996424630353) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996424630353 : Int) * 2199023255552 = (2996424630353 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.lo) = q11EdgeS000G000082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082F01.l.hi = N3.frac (2996424630355) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996424630355 : Int) * 2199023255552 = (2996424630355 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F01LogValue.hi) = q11EdgeS000G000082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082F01.a.lo = N3.frac (863430821681) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (863430821681 : Int) * 549755813888 = (863430821681 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G000082F01AtanValue.lo = q11EdgeS000G000082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082F01.a.hi = N3.frac (431715410841) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (431715410841 : Int) * 274877906944 = (431715410841 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G000082F01AtanValue.hi = q11EdgeS000G000082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082F01_exact : edge (q11EdgeS000G000082X + frequencyEdge 1) q11EdgeS000G000082Y = q11EdgeS000G000082F01 := by
  rw [q11EdgeS000G000082F01U_exact]
  exact q11EdgeS000G000082F01AtU_exact

end Li2Lean.P0.Q11Data
end
