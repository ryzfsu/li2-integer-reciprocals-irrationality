/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082F00U : Rat := ((908414159849646917949 : Rat) / 312969296311169005000)
def q11EdgeS001G010082F00LogArgument : Rat := ((825985359810777793528221814962234738366601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082F00AtanArgument : Rat := ((908414159849646917949 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082F00U_exact : q11EdgeS001G010082X + frequencyEdge 0 = q11EdgeS001G010082F00U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 2 + (1 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (908414159849646917949 : Int) * 312969296311169005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G010082X + frequencyEdge 0) = N3.frac (908414159849646917949) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082F00U = N3.frac (908414159849646917949) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908414159849646917949 : Int) * 312969296311169005000 = (908414159849646917949 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X + frequencyEdge 0) = q11EdgeS001G010082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082F00LogArgument_exact : q11EdgeS001G010082F00U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082F00LogArgument := by
  have hBridge1 : q11EdgeS001G010082F00U = N3.frac (908414159849646917949) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908414159849646917949 : Int) * (908414159849646917949 : Int) * (97949780433508304960567109672690025000000 : Int) = (825216285815339862553065564962234738366601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082F00U * q11EdgeS001G010082F00U) = N3.frac (825216285815339862553065564962234738366601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00U ^ 2) = (q11EdgeS001G010082F00U * q11EdgeS001G010082F00U) := pow_two q11EdgeS001G010082F00U
  have hBridge8 : (q11EdgeS001G010082F00U ^ 2) = N3.frac (825216285815339862553065564962234738366601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((825216285815339862553065564962234738366601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (825985359810777793528221814962234738366601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082F00U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (825985359810777793528221814962234738366601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082F00LogArgument = N3.frac (825985359810777793528221814962234738366601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (825985359810777793528221814962234738366601 : Int) * 97949780433508304960567109672690025000000 = (825985359810777793528221814962234738366601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082F00U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082F00AtanArgument_exact : q11EdgeS001G010082F00U / q11EdgeS001G010082Y = q11EdgeS001G010082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G010082F00U = N3.frac (908414159849646917949) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908414159849646917949 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (908414159849646917949 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082F00U / q11EdgeS001G010082Y) = N3.frac (908414159849646917949) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082F00AtanArgument = N3.frac (908414159849646917949) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908414159849646917949 : Int) * 27732183387500000000 = (908414159849646917949 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082F00U / q11EdgeS001G010082Y) = q11EdgeS001G010082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082F00LogK : Int := 3
def q11EdgeS001G010082F00LogDown : Rat := ((1158987421239 : Rat) / 1099511627776)
def q11EdgeS001G010082F00LogUp : Rat := ((144873427655 : Rat) / 137438953472)
def q11EdgeS001G010082F00LogY : Rat := ((59475793463 : Rat) / 2258499049015)
theorem q11EdgeS001G010082F00LogK_exact : logRed q11EdgeS001G010082F00LogArgument = q11EdgeS001G010082F00LogK := by
  have hBridge1 : q11EdgeS001G010082F00LogArgument = N3.frac (825985359810777793528221814962234738366601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (44940634723003745005936528824040461193401 : Int) * 825985359810777793528221814962234738366601 + (-378972838708949725080919201383819755105516 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082F00LogArgument.num = (825985359810777793528221814962234738366601 : Int) ∧ q11EdgeS001G010082F00LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (44940634723003745005936528824040461193401) (-378972838708949725080919201383819755105516) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 825985359810777793528221814962234738366601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (825985359810777793528221814962234738366601 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 825985359810777793528221814962234738366601 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (783598243468066439684536877381520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (825985359810777793528221814962234738366601 : Int) * 1 * (783598243468066439684536877381520200000000 : Int) = (825985359810777793528221814962234738366601 : Int) * 97949780433508304960567109672690025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082F00LogArgument / pow2z (3 : Int)) = N3.frac (825985359810777793528221814962234738366601) (783598243468066439684536877381520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (783598243468066439684536877381520200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783598243468066439684536877381520199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (825985359810777793528221814962234738366601 : Int) * 3 ≤ (4 : Int) * 783598243468066439684536877381520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656436894439932378153482064639376584900197 rfl
  have hBridge42 : (q11EdgeS001G010082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (783598243468066439684536877381520200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783598243468066439684536877381520199999999 rfl
  have hInt45 : (2 : Int) * 783598243468066439684536877381520200000000 ≤ (825985359810777793528221814962234738366601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 910759592496200501215591690123663815099803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G010082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G010082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 825985359810777793528221814962234738366601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G010082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G010082F00LogDown_exact : rdn (q11EdgeS001G010082F00LogArgument / pow2z q11EdgeS001G010082F00LogK) = q11EdgeS001G010082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F00LogArgument = N3.frac (825985359810777793528221814962234738366601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783598243468066439684536877381520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825985359810777793528221814962234738366601 : Int) * 1 * (783598243468066439684536877381520200000000 : Int) = (825985359810777793528221814962234738366601 : Int) * 97949780433508304960567109672690025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F00LogArgument / pow2z q11EdgeS001G010082F00LogK) = N3.frac (825985359810777793528221814962234738366601) (783598243468066439684536877381520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783598243468066439684536877381520200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158987421239 : Int) * 783598243468066439684536877381520200000000 ≤ (825985359810777793528221814962234738366601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228944135347477783514145796487417142309376 rfl
  have hInt18 : (825985359810777793528221814962234738366601 : Int) * 1099511627776 < ((1158987421239 : Int)+1) * 783598243468066439684536877381520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554654108120588656170391080894103057690623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082F00LogArgument / pow2z q11EdgeS001G010082F00LogK)) = N3.frac (1158987421239) 1099511627776 := root129_rdn_cert (1158987421239 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F00LogDown = N3.frac (1158987421239) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158987421239 : Int) * 1099511627776 = (1158987421239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082F00LogArgument / pow2z q11EdgeS001G010082F00LogK)) = q11EdgeS001G010082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F00LogUp_exact : rup (q11EdgeS001G010082F00LogArgument / pow2z q11EdgeS001G010082F00LogK) = q11EdgeS001G010082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F00LogArgument = N3.frac (825985359810777793528221814962234738366601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783598243468066439684536877381520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825985359810777793528221814962234738366601 : Int) * 1 * (783598243468066439684536877381520200000000 : Int) = (825985359810777793528221814962234738366601 : Int) * 97949780433508304960567109672690025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F00LogArgument / pow2z q11EdgeS001G010082F00LogK) = N3.frac (825985359810777793528221814962234738366601) (783598243468066439684536877381520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783598243468066439684536877381520200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158987421240 : Int)-1) * 783598243468066439684536877381520200000000 < (825985359810777793528221814962234738366601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228944135347477783514145796487417142309375 rfl
  have hInt18 : (825985359810777793528221814962234738366601 : Int) * 1099511627776 ≤ (1158987421240 : Int) * 783598243468066439684536877381520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554654108120588656170391080894103057690624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082F00LogArgument / pow2z q11EdgeS001G010082F00LogK)) = N3.frac (1158987421240) 1099511627776 := root129_rup_cert (1158987421240 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F00LogUp = N3.frac (144873427655) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158987421240 : Int) * 137438953472 = (144873427655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082F00LogArgument / pow2z q11EdgeS001G010082F00LogK)) = q11EdgeS001G010082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F00LogY_exact : logCoordinate q11EdgeS001G010082F00LogDown = q11EdgeS001G010082F00LogY := by
  have hBridge1 : q11EdgeS001G010082F00LogDown = N3.frac (1158987421239) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1158987421239 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59475793463 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082F00LogDown - (1 : Rat)) = N3.frac (59475793463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1158987421239 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258499049015 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082F00LogDown + (1 : Rat)) = N3.frac (2258499049015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59475793463 : Int) * 1099511627776 * (2258499049015 : Int) = (59475793463 : Int) * 1099511627776 * (2258499049015 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082F00LogDown - (1 : Rat)) / (q11EdgeS001G010082F00LogDown + (1 : Rat))) = N3.frac (59475793463) (2258499049015) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082F00LogDown = ((q11EdgeS001G010082F00LogDown - (1 : Rat)) / (q11EdgeS001G010082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082F00LogDown = N3.frac (59475793463) (2258499049015) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt23 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59475793463 : Int) * 2258499049015 = (59475793463 : Int) * 2258499049015 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082F00LogDown = q11EdgeS001G010082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082F00LogH0 : Rat := ((2393496397505369429186557617840047001428547032629372664884063434841428036248256955731320766710796188151756598020328826896170812 : Rat) / 2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125)
def q11EdgeS001G010082F00LogH1 : Rat := ((156441523112740631646506409635697498938529751153127928002441002809191754338667057218102426811593362823 : Rat) / 469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125)
def q11EdgeS001G010082F00LogH2 : Rat := ((18403392693169092337375263184810844342839742793511866494705007305536762714592 : Rat) / 91971380806742468912566292639632626175938702356286565207702378447865099953125)
def q11EdgeS001G010082F00LogH3 : Rat := ((2577206172903370653710602167175059483102874819300943 : Rat) / 18030712256134805853644858720726405133848628504583125)
def q11EdgeS001G010082F00LogH4 : Rat := ((56140833828490733998963796 : Rat) / 504980977485764277874552275)
def q11EdgeS001G010082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F00LogP1 : Rat := ((3537370008053433532369 : Rat) / 5100817954401659372470225)
def q11EdgeS001G010082F00LogP2 : Rat := ((12512986573875948413650050720285428970752161 : Rat) / 26018343803946328793138324272332474940618511550625)
def q11EdgeS001G010082F00LogP3 : Rat := ((44263063417604069304128930124967817827153866756415023949070199409 : Rat) / 132714835218964601605434765713755593327472874972996486591201123301392640625)
def q11EdgeS001G010082F00LogP4 : Rat := ((156574832997999745807054754790777143240163623374321268704515058096556477979574086169921 : Rat) / 676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625)
def q11EdgeS001G010082F00LogP5 : Rat := ((553863118263099371216668633140524413778343090642920445782288701209864305336308075125044344783562068987672849 : Rat) / 3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625)
def q11EdgeS001G010082F00LogP6 : Rat := ((1959218783110839631723208687855815321012554006163552067565314139917447140289410792216828031870533854962973717880886220239023949281 : Rat) / 17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625)
theorem q11EdgeS001G010082F00LogH6_exact : hsum (q11EdgeS001G010082F00LogY ^ 2) 6 0 = q11EdgeS001G010082F00LogH6 := by
  have hBridge1 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt2 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge6 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge8 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082F00LogH5_exact : hsum (q11EdgeS001G010082F00LogY ^ 2) 5 1 = q11EdgeS001G010082F00LogH5 := by
  have hBridge1 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt2 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge6 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge8 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3537370008053433532369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5100817954401659372470225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH6)) = q11EdgeS001G010082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 5 0 q11EdgeS001G010082F00LogH6 q11EdgeS001G010082F00LogH5 q11EdgeS001G010082F00LogH6_exact hBridge32
theorem q11EdgeS001G010082F00LogH4_exact : hsum (q11EdgeS001G010082F00LogY ^ 2) 4 2 = q11EdgeS001G010082F00LogH4 := by
  have hBridge1 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt2 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge6 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge8 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F00LogH4 = N3.frac (56140833828490733998963796) (504980977485764277874552275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56108997498418253097172475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3537370008053433532369 : Int) * (1 : Int) * (56108997498418253097172475 : Int) = (3537370008053433532369 : Int) * 5100817954401659372470225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH5) = N3.frac (3537370008053433532369) (56108997498418253097172475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56108997498418253097172475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504980977485764277874552275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56108997498418253097172475 + (3537370008053433532369 : Int) * 9) * (504980977485764277874552275 : Int) = (56140833828490733998963796 : Int) * 9 * 56108997498418253097172475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH5)) = N3.frac (56140833828490733998963796) (504980977485764277874552275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504980977485764277874552275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504980977485764277874552275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56140833828490733998963796 : Int) * 504980977485764277874552275 = (56140833828490733998963796 : Int) * 504980977485764277874552275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH5)) = q11EdgeS001G010082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 4 1 q11EdgeS001G010082F00LogH5 q11EdgeS001G010082F00LogH4 q11EdgeS001G010082F00LogH5_exact hBridge32
theorem q11EdgeS001G010082F00LogH3_exact : hsum (q11EdgeS001G010082F00LogY ^ 2) 3 3 = q11EdgeS001G010082F00LogH3 := by
  have hBridge1 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt2 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge6 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge8 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F00LogH3 = N3.frac (2577206172903370653710602167175059483102874819300943) (18030712256134805853644858720726405133848628504583125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F00LogH4 = N3.frac (56140833828490733998963796) (504980977485764277874552275) := rfl
  have hInt19 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504980977485764277874552275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2575816036590686550520694102960915019121232643511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3537370008053433532369 : Int) * (56140833828490733998963796 : Int) * (2575816036590686550520694102960915019121232643511875 : Int) = (198590901812014741415437744877780568806025112724 : Int) * 5100817954401659372470225 * 504980977485764277874552275 := rfl
  have hBridge23 : ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH4) = N3.frac (198590901812014741415437744877780568806025112724) (2575816036590686550520694102960915019121232643511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2575816036590686550520694102960915019121232643511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18030712256134805853644858720726405133848628504583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2575816036590686550520694102960915019121232643511875 + (198590901812014741415437744877780568806025112724 : Int) * 7) * (18030712256134805853644858720726405133848628504583125 : Int) = (2577206172903370653710602167175059483102874819300943 : Int) * 7 * 2575816036590686550520694102960915019121232643511875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH4)) = N3.frac (2577206172903370653710602167175059483102874819300943) (18030712256134805853644858720726405133848628504583125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18030712256134805853644858720726405133848628504583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18030712256134805853644858720726405133848628504583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2577206172903370653710602167175059483102874819300943 : Int) * 18030712256134805853644858720726405133848628504583125 = (2577206172903370653710602167175059483102874819300943 : Int) * 18030712256134805853644858720726405133848628504583125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH4)) = q11EdgeS001G010082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 3 2 q11EdgeS001G010082F00LogH4 q11EdgeS001G010082F00LogH3 q11EdgeS001G010082F00LogH4_exact hBridge32
theorem q11EdgeS001G010082F00LogH2_exact : hsum (q11EdgeS001G010082F00LogY ^ 2) 2 4 = q11EdgeS001G010082F00LogH2 := by
  have hBridge1 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt2 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge6 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge8 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F00LogH2 = N3.frac (18403392693169092337375263184810844342839742793511866494705007305536762714592) (91971380806742468912566292639632626175938702356286565207702378447865099953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F00LogH3 = N3.frac (2577206172903370653710602167175059483102874819300943) (18030712256134805853644858720726405133848628504583125) := rfl
  have hInt19 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18030712256134805853644858720726405133848628504583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91971380806742468912566292639632626175938702356286565207702378447865099953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3537370008053433532369 : Int) * (2577206172903370653710602167175059483102874819300943 : Int) * (91971380806742468912566292639632626175938702356286565207702378447865099953125 : Int) = (9116531820598554862004656884319107652002322254553453164531615963742723967 : Int) * 5100817954401659372470225 * 18030712256134805853644858720726405133848628504583125 := rfl
  have hBridge23 : ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH3) = N3.frac (9116531820598554862004656884319107652002322254553453164531615963742723967) (91971380806742468912566292639632626175938702356286565207702378447865099953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91971380806742468912566292639632626175938702356286565207702378447865099953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91971380806742468912566292639632626175938702356286565207702378447865099953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91971380806742468912566292639632626175938702356286565207702378447865099953125 + (9116531820598554862004656884319107652002322254553453164531615963742723967 : Int) * 5) * (91971380806742468912566292639632626175938702356286565207702378447865099953125 : Int) = (18403392693169092337375263184810844342839742793511866494705007305536762714592 : Int) * 5 * 91971380806742468912566292639632626175938702356286565207702378447865099953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH3)) = N3.frac (18403392693169092337375263184810844342839742793511866494705007305536762714592) (91971380806742468912566292639632626175938702356286565207702378447865099953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91971380806742468912566292639632626175938702356286565207702378447865099953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91971380806742468912566292639632626175938702356286565207702378447865099953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18403392693169092337375263184810844342839742793511866494705007305536762714592 : Int) * 91971380806742468912566292639632626175938702356286565207702378447865099953125 = (18403392693169092337375263184810844342839742793511866494705007305536762714592 : Int) * 91971380806742468912566292639632626175938702356286565207702378447865099953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH3)) = q11EdgeS001G010082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 2 3 q11EdgeS001G010082F00LogH3 q11EdgeS001G010082F00LogH2 q11EdgeS001G010082F00LogH3_exact hBridge32
theorem q11EdgeS001G010082F00LogH1_exact : hsum (q11EdgeS001G010082F00LogY ^ 2) 1 5 = q11EdgeS001G010082F00LogH1 := by
  have hBridge1 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt2 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge6 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge8 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F00LogH1 = N3.frac (156441523112740631646506409635697498938529751153127928002441002809191754338667057218102426811593362823) (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F00LogH2 = N3.frac (18403392693169092337375263184810844342839742793511866494705007305536762714592) (91971380806742468912566292639632626175938702356286565207702378447865099953125) := rfl
  have hInt19 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91971380806742468912566292639632626175938702356286565207702378447865099953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3537370008053433532369 : Int) * (18403392693169092337375263184810844342839742793511866494705007305536762714592 : Int) * (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 : Int) = (65099609359246051985983742211655932925403259988538361460406334451557063342977184840165623940628448 : Int) * 5100817954401659372470225 * 91971380806742468912566292639632626175938702356286565207702378447865099953125 := rfl
  have hBridge23 : ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH2) = N3.frac (65099609359246051985983742211655932925403259988538361460406334451557063342977184840165623940628448) (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 + (65099609359246051985983742211655932925403259988538361460406334451557063342977184840165623940628448 : Int) * 3) * (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 : Int) = (156441523112740631646506409635697498938529751153127928002441002809191754338667057218102426811593362823 : Int) * 3 * 469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH2)) = N3.frac (156441523112740631646506409635697498938529751153127928002441002809191754338667057218102426811593362823) (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156441523112740631646506409635697498938529751153127928002441002809191754338667057218102426811593362823 : Int) * 469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 = (156441523112740631646506409635697498938529751153127928002441002809191754338667057218102426811593362823 : Int) * 469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH2)) = q11EdgeS001G010082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 1 4 q11EdgeS001G010082F00LogH2 q11EdgeS001G010082F00LogH1 q11EdgeS001G010082F00LogH2_exact hBridge32
theorem q11EdgeS001G010082F00LogH0_exact : hsum (q11EdgeS001G010082F00LogY ^ 2) 0 6 = q11EdgeS001G010082F00LogH0 := by
  have hBridge1 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt2 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge6 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge8 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F00LogH0 = N3.frac (2393496397505369429186557617840047001428547032629372664884063434841428036248256955731320766710796188151756598020328826896170812) (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F00LogH1 = N3.frac (156441523112740631646506409635697498938529751153127928002441002809191754338667057218102426811593362823) (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125) := rfl
  have hInt19 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3537370008053433532369 : Int) * (156441523112740631646506409635697498938529751153127928002441002809191754338667057218102426811593362823 : Int) * (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 : Int) = (553391551873206736258427719602463644910801993152202420502528330343194991353122490437118501665522879457737140000868331717687 : Int) * 5100817954401659372470225 * 469129270510144156783561277680457529016813043679418168922941789424220591825972240099786783562958203125 := rfl
  have hBridge23 : ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH1) = N3.frac (553391551873206736258427719602463644910801993152202420502528330343194991353122490437118501665522879457737140000868331717687) (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 + (553391551873206736258427719602463644910801993152202420502528330343194991353122490437118501665522879457737140000868331717687 : Int) * 1) * (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 : Int) = (2393496397505369429186557617840047001428547032629372664884063434841428036248256955731320766710796188151756598020328826896170812 : Int) * 1 * 2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH1)) = N3.frac (2393496397505369429186557617840047001428547032629372664884063434841428036248256955731320766710796188151756598020328826896170812) (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2393496397505369429186557617840047001428547032629372664884063434841428036248256955731320766710796188151756598020328826896170812 : Int) * 2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 = (2393496397505369429186557617840047001428547032629372664884063434841428036248256955731320766710796188151756598020328826896170812 : Int) * 2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F00LogY ^ 2) * q11EdgeS001G010082F00LogH1)) = q11EdgeS001G010082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 0 5 q11EdgeS001G010082F00LogH1 q11EdgeS001G010082F00LogH0 q11EdgeS001G010082F00LogH1_exact hBridge32
theorem q11EdgeS001G010082F00LogP0_exact : (q11EdgeS001G010082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F00LogP0 := by
  have hBridge1 : q11EdgeS001G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082F00LogP1_exact : (q11EdgeS001G010082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F00LogP1 := by
  have hBridge1 : q11EdgeS001G010082F00LogP1 = N3.frac (3537370008053433532369) (5100817954401659372470225) := rfl
  have hBridge2 : q11EdgeS001G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt4 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge8 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge10 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3537370008053433532369 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 1 * 5100817954401659372470225 := rfl
  have hBridge15 : (q11EdgeS001G010082F00LogP0 * (q11EdgeS001G010082F00LogY ^ 2)) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3537370008053433532369 : Int) * 5100817954401659372470225 = (3537370008053433532369 : Int) * 5100817954401659372470225 := rfl
  have hBridge19 : (q11EdgeS001G010082F00LogP0 * (q11EdgeS001G010082F00LogY ^ 2)) = q11EdgeS001G010082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 0 q11EdgeS001G010082F00LogP0 q11EdgeS001G010082F00LogP1 q11EdgeS001G010082F00LogP0_exact hBridge19
theorem q11EdgeS001G010082F00LogP2_exact : (q11EdgeS001G010082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F00LogP2 := by
  have hBridge1 : q11EdgeS001G010082F00LogP2 = N3.frac (12512986573875948413650050720285428970752161) (26018343803946328793138324272332474940618511550625) := rfl
  have hBridge2 : q11EdgeS001G010082F00LogP1 = N3.frac (3537370008053433532369) (5100817954401659372470225) := rfl
  have hBridge3 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt4 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge8 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge10 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge9.trans hBridge8
  have hInt11 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26018343803946328793138324272332474940618511550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3537370008053433532369 : Int) * (3537370008053433532369 : Int) * (26018343803946328793138324272332474940618511550625 : Int) = (12512986573875948413650050720285428970752161 : Int) * 5100817954401659372470225 * 5100817954401659372470225 := rfl
  have hBridge15 : (q11EdgeS001G010082F00LogP1 * (q11EdgeS001G010082F00LogY ^ 2)) = N3.frac (12512986573875948413650050720285428970752161) (26018343803946328793138324272332474940618511550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26018343803946328793138324272332474940618511550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26018343803946328793138324272332474940618511550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12512986573875948413650050720285428970752161 : Int) * 26018343803946328793138324272332474940618511550625 = (12512986573875948413650050720285428970752161 : Int) * 26018343803946328793138324272332474940618511550625 := rfl
  have hBridge19 : (q11EdgeS001G010082F00LogP1 * (q11EdgeS001G010082F00LogY ^ 2)) = q11EdgeS001G010082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 1 q11EdgeS001G010082F00LogP1 q11EdgeS001G010082F00LogP2 q11EdgeS001G010082F00LogP1_exact hBridge19
theorem q11EdgeS001G010082F00LogP3_exact : (q11EdgeS001G010082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F00LogP3 := by
  have hBridge1 : q11EdgeS001G010082F00LogP3 = N3.frac (44263063417604069304128930124967817827153866756415023949070199409) (132714835218964601605434765713755593327472874972996486591201123301392640625) := rfl
  have hBridge2 : q11EdgeS001G010082F00LogP2 = N3.frac (12512986573875948413650050720285428970752161) (26018343803946328793138324272332474940618511550625) := rfl
  have hBridge3 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt4 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge8 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge10 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge9.trans hBridge8
  have hInt11 : (26018343803946328793138324272332474940618511550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132714835218964601605434765713755593327472874972996486591201123301392640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12512986573875948413650050720285428970752161 : Int) * (3537370008053433532369 : Int) * (132714835218964601605434765713755593327472874972996486591201123301392640625 : Int) = (44263063417604069304128930124967817827153866756415023949070199409 : Int) * 26018343803946328793138324272332474940618511550625 * 5100817954401659372470225 := rfl
  have hBridge15 : (q11EdgeS001G010082F00LogP2 * (q11EdgeS001G010082F00LogY ^ 2)) = N3.frac (44263063417604069304128930124967817827153866756415023949070199409) (132714835218964601605434765713755593327472874972996486591201123301392640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132714835218964601605434765713755593327472874972996486591201123301392640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132714835218964601605434765713755593327472874972996486591201123301392640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44263063417604069304128930124967817827153866756415023949070199409 : Int) * 132714835218964601605434765713755593327472874972996486591201123301392640625 = (44263063417604069304128930124967817827153866756415023949070199409 : Int) * 132714835218964601605434765713755593327472874972996486591201123301392640625 := rfl
  have hBridge19 : (q11EdgeS001G010082F00LogP2 * (q11EdgeS001G010082F00LogY ^ 2)) = q11EdgeS001G010082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 2 q11EdgeS001G010082F00LogP2 q11EdgeS001G010082F00LogP3 q11EdgeS001G010082F00LogP2_exact hBridge19
theorem q11EdgeS001G010082F00LogP4_exact : (q11EdgeS001G010082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F00LogP4 := by
  have hBridge1 : q11EdgeS001G010082F00LogP4 = N3.frac (156574832997999745807054754790777143240163623374321268704515058096556477979574086169921) (676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625) := rfl
  have hBridge2 : q11EdgeS001G010082F00LogP3 = N3.frac (44263063417604069304128930124967817827153866756415023949070199409) (132714835218964601605434765713755593327472874972996486591201123301392640625) := rfl
  have hBridge3 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt4 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge8 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge10 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge9.trans hBridge8
  have hInt11 : (132714835218964601605434765713755593327472874972996486591201123301392640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44263063417604069304128930124967817827153866756415023949070199409 : Int) * (3537370008053433532369 : Int) * (676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625 : Int) = (156574832997999745807054754790777143240163623374321268704515058096556477979574086169921 : Int) * 132714835218964601605434765713755593327472874972996486591201123301392640625 * 5100817954401659372470225 := rfl
  have hBridge15 : (q11EdgeS001G010082F00LogP3 * (q11EdgeS001G010082F00LogY ^ 2)) = N3.frac (156574832997999745807054754790777143240163623374321268704515058096556477979574086169921) (676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156574832997999745807054754790777143240163623374321268704515058096556477979574086169921 : Int) * 676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625 = (156574832997999745807054754790777143240163623374321268704515058096556477979574086169921 : Int) * 676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625 := rfl
  have hBridge19 : (q11EdgeS001G010082F00LogP3 * (q11EdgeS001G010082F00LogY ^ 2)) = q11EdgeS001G010082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 3 q11EdgeS001G010082F00LogP3 q11EdgeS001G010082F00LogP4 q11EdgeS001G010082F00LogP3_exact hBridge19
theorem q11EdgeS001G010082F00LogP5_exact : (q11EdgeS001G010082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F00LogP5 := by
  have hBridge1 : q11EdgeS001G010082F00LogP5 = N3.frac (553863118263099371216668633140524413778343090642920445782288701209864305336308075125044344783562068987672849) (3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625) := rfl
  have hBridge2 : q11EdgeS001G010082F00LogP4 = N3.frac (156574832997999745807054754790777143240163623374321268704515058096556477979574086169921) (676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625) := rfl
  have hBridge3 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt4 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge8 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge10 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge9.trans hBridge8
  have hInt11 : (676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156574832997999745807054754790777143240163623374321268704515058096556477979574086169921 : Int) * (3537370008053433532369 : Int) * (3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625 : Int) = (553863118263099371216668633140524413778343090642920445782288701209864305336308075125044344783562068987672849 : Int) * 676954214300352318590997514690414904786166008195408613164418166557316871321749264213256541937890625 * 5100817954401659372470225 := rfl
  have hBridge15 : (q11EdgeS001G010082F00LogP4 * (q11EdgeS001G010082F00LogY ^ 2)) = N3.frac (553863118263099371216668633140524413778343090642920445782288701209864305336308075125044344783562068987672849) (3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (553863118263099371216668633140524413778343090642920445782288701209864305336308075125044344783562068987672849 : Int) * 3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625 = (553863118263099371216668633140524413778343090642920445782288701209864305336308075125044344783562068987672849 : Int) * 3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625 := rfl
  have hBridge19 : (q11EdgeS001G010082F00LogP4 * (q11EdgeS001G010082F00LogY ^ 2)) = q11EdgeS001G010082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 4 q11EdgeS001G010082F00LogP4 q11EdgeS001G010082F00LogP5 q11EdgeS001G010082F00LogP4_exact hBridge19
theorem q11EdgeS001G010082F00LogP6_exact : (q11EdgeS001G010082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F00LogP6 := by
  have hBridge1 : q11EdgeS001G010082F00LogP6 = N3.frac (1959218783110839631723208687855815321012554006163552067565314139917447140289410792216828031870533854962973717880886220239023949281) (17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625) := rfl
  have hBridge2 : q11EdgeS001G010082F00LogP5 = N3.frac (553863118263099371216668633140524413778343090642920445782288701209864305336308075125044344783562068987672849) (3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625) := rfl
  have hBridge3 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hInt4 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge8 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge10 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge9.trans hBridge8
  have hInt11 : (3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (553863118263099371216668633140524413778343090642920445782288701209864305336308075125044344783562068987672849 : Int) * (3537370008053433532369 : Int) * (17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625 : Int) = (1959218783110839631723208687855815321012554006163552067565314139917447140289410792216828031870533854962973717880886220239023949281 : Int) * 3453020210611105660101441832785634253656040736848802976137894525990021415955128186494781599147374697362624618874932119140625 * 5100817954401659372470225 := rfl
  have hBridge15 : (q11EdgeS001G010082F00LogP5 * (q11EdgeS001G010082F00LogY ^ 2)) = N3.frac (1959218783110839631723208687855815321012554006163552067565314139917447140289410792216828031870533854962973717880886220239023949281) (17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1959218783110839631723208687855815321012554006163552067565314139917447140289410792216828031870533854962973717880886220239023949281 : Int) * 17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625 = (1959218783110839631723208687855815321012554006163552067565314139917447140289410792216828031870533854962973717880886220239023949281 : Int) * 17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625 := rfl
  have hBridge19 : (q11EdgeS001G010082F00LogP5 * (q11EdgeS001G010082F00LogY ^ 2)) = q11EdgeS001G010082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00LogY ^ 2) 5 q11EdgeS001G010082F00LogP5 q11EdgeS001G010082F00LogP6 q11EdgeS001G010082F00LogP5_exact hBridge19
def q11EdgeS001G010082F00LogPositive : QI := ⟨((1172146545899 : Rat) / 549755813888), ((293036636475 : Rat) / 137438953472)⟩
theorem q11EdgeS001G010082F00LogPositive_exact : logPos q11EdgeS001G010082F00LogArgument q11EdgeS001G010082F00LogK = q11EdgeS001G010082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082F00LogArgument q11EdgeS001G010082F00LogK q11EdgeS001G010082F00LogDown q11EdgeS001G010082F00LogUp q11EdgeS001G010082F00LogY q11EdgeS001G010082F00LogH0 q11EdgeS001G010082F00LogP6 q11EdgeS001G010082F00LogPositive
    q11EdgeS001G010082F00LogDown_exact q11EdgeS001G010082F00LogUp_exact q11EdgeS001G010082F00LogY_exact q11EdgeS001G010082F00LogH0_exact q11EdgeS001G010082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F00LogDown = N3.frac (1158987421239) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082F00LogUp = N3.frac (144873427655) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G010082F00LogY = N3.frac (59475793463) (2258499049015) := rfl
  have hBridge7 : q11EdgeS001G010082F00LogH0 = N3.frac (2393496397505369429186557617840047001428547032629372664884063434841428036248256955731320766710796188151756598020328826896170812) (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125) := rfl
  have hBridge8 : q11EdgeS001G010082F00LogP6 = N3.frac (1959218783110839631723208687855815321012554006163552067565314139917447140289410792216828031870533854962973717880886220239023949281) (17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1158987421239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158987421238 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2258499049015 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258499049014 rfl
  have hInt15 : (0 : Int) * 2258499049015 ≤ (59475793463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59475793463 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G010082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59475793463 : Int) * (2393496397505369429186557617840047001428547032629372664884063434841428036248256955731320766710796188151756598020328826896170812 : Int) * (5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 : Int) = (142355097392463900603813904974603919627176729264846090443902469690819132039879008092829168041094119938801563124504591983821734560081001956 : Int) * 2258499049015 * 2392943005953496222450299190120444537783636230636220462463560906511084841256903833240883648209130665272298860880327958564453125 := rfl
  have hBridge21 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0) = N3.frac (142355097392463900603813904974603919627176729264846090443902469690819132039879008092829168041094119938801563124504591983821734560081001956) (5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (142355097392463900603813904974603919627176729264846090443902469690819132039879008092829168041094119938801563124504591983821734560081001956 : Int) * (5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 : Int) = (284710194784927801207627809949207839254353458529692180887804939381638264079758016185658336082188239877603126249009183967643469120162003912 : Int) * 1 * 5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) = N3.frac (284710194784927801207627809949207839254353458529692180887804939381638264079758016185658336082188239877603126249009183967643469120162003912) (5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39779457529919117703431734593381699251865059426677780521201947376739021261887516108873919291207428107276671646471953815087093601769994623666202958029447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59475793463 : Int) * (1959218783110839631723208687855815321012554006163552067565314139917447140289410792216828031870533854962973717880886220239023949281 : Int) * (39779457529919117703431734593381699251865059426677780521201947376739021261887516108873919291207428107276671646471953815087093601769994623666202958029447021484375 : Int) = (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103 : Int) * 2258499049015 * 17613227487196926993757516826156226776198530081840562497387325195760226943514251045726787696124252958157791038370097161600151793708367572910400390625 := rfl
  have hBridge31 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) = N3.frac (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103) (39779457529919117703431734593381699251865059426677780521201947376739021261887516108873919291207428107276671646471953815087093601769994623666202958029447021484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2258499049015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59475793463 : Int) * (59475793463 : Int) * (5100817954401659372470225 : Int) = (3537370008053433532369 : Int) * 2258499049015 * 2258499049015 := rfl
  have hBridge36 : (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) = N3.frac (3537370008053433532369) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G010082F00LogY ^ 2) = (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogY) := pow_two q11EdgeS001G010082F00LogY
  have hBridge38 : (q11EdgeS001G010082F00LogY ^ 2) = N3.frac (3537370008053433532369) (5100817954401659372470225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5100817954401659372470225 - (3537370008053433532369 : Int) * 1) * (5100817954401659372470225 : Int) = (5097280584393605938937856 : Int) * 1 * 5100817954401659372470225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2)) = N3.frac (5097280584393605938937856) (5100817954401659372470225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39779457529919117703431734593381699251865059426677780521201947376739021261887516108873919291207428107276671646471953815087093601769994623666202958029447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5100817954401659372470225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39751870844555931194417581210339125140109832348086189272888283870876096581027889616773150984598853369698398141476879042018804179897861226120692000358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5097280584393605938937856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103 : Int) * 5100817954401659372470225 * (39751870844555931194417581210339125140109832348086189272888283870876096581027889616773150984598853369698398141476879042018804179897861226120692000358400000000000 : Int) = (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103 : Int) * 39779457529919117703431734593381699251865059426677780521201947376739021261887516108873919291207428107276671646471953815087093601769994623666202958029447021484375 * (5097280584393605938937856 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))) = N3.frac (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103) (39751870844555931194417581210339125140109832348086189272888283870876096581027889616773150984598853369698398141476879042018804179897861226120692000358400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39751870844555931194417581210339125140109832348086189272888283870876096581027889616773150984598853369698398141476879042018804179897861226120692000358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19875935422277965597208790605169562570054916174043094636444141935438048290513944808386575492299426684849199070738439521009402089948930613060346000179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103 : Int) * (19875935422277965597208790605169562570054916174043094636444141935438048290513944808386575492299426684849199070738439521009402089948930613060346000179200000000000 : Int) = (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103 : Int) * 1 * 39751870844555931194417581210339125140109832348086189272888283870876096581027889616773150984598853369698398141476879042018804179897861226120692000358400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2)))) = N3.frac (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103) (19875935422277965597208790605169562570054916174043094636444141935438048290513944808386575492299426684849199070738439521009402089948930613060346000179200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G010082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G010082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G010082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G010082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((144873427655 : Int) * 1099511627776 - (1158987421239 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G010082F00LogUp - q11EdgeS001G010082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158987421239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1158987421239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1158987421239 : Int) = (1 : Int) * 1099511627776 * (1158987421239 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G010082F00LogUp - q11EdgeS001G010082F00LogDown) / q11EdgeS001G010082F00LogDown) = N3.frac (1) (1158987421239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19875935422277965597208790605169562570054916174043094636444141935438048290513944808386575492299426684849199070738439521009402089948930613060346000179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4591341082546210052955230629794168953682685636203954861018596787086189155108721250737298938721167564200164985340579529353171882778202971616939926041395200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((284710194784927801207627809949207839254353458529692180887804939381638264079758016185658336082188239877603126249009183967643469120162003912 : Int) * 19875935422277965597208790605169562570054916174043094636444141935438048290513944808386575492299426684849199070738439521009402089948930613060346000179200000000000 - (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103 : Int) * 5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875) * (4591341082546210052955230629794168953682685636203954861018596787086189155108721250737298938721167564200164985340579529353171882778202971616939926041395200000000000 : Int) = (241874624676022360053241534193779901682852602784214777712407252024360256029748489303813630723224725901558136779507892509750820898569926178775589441549477985608319 : Int) * 5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 * 19875935422277965597208790605169562570054916174043094636444141935438048290513944808386575492299426684849199070738439521009402089948930613060346000179200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))))) = N3.frac (241874624676022360053241534193779901682852602784214777712407252024360256029748489303813630723224725901558136779507892509750820898569926178775589441549477985608319) (4591341082546210052955230629794168953682685636203954861018596787086189155108721250737298938721167564200164985340579529353171882778202971616939926041395200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G010082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4591341082546210052955230629794168953682685636203954861018596787086189155108721250737298938721167564200164985340579529353171882778202971616939926041395200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((241874624676022360053241534193779901682852602784214777712407252024360256029748489303813630723224725901558136779507892509750820898569926178775589441549477985608319 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4591341082546210052955230629794168953682685636203954861018596787086189155108721250737298938721167564200164985340579529353171882778202971616939926041395200000000000) * (44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 : Int) = (95598632849061330303221795361095841645459377293405528111315421186703083736999428157050164573787454268311989884969695293333261579852050617464427626097493198047526490655623 : Int) * 4591341082546210052955230629794168953682685636203954861018596787086189155108721250737298938721167564200164985340579529353171882778202971616939926041395200000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))))) + ((q11EdgeS001G010082F00LogK : Rat) * L2.lo)) = N3.frac (95598632849061330303221795361095841645459377293405528111315421186703083736999428157050164573787454268311989884969695293333261579852050617464427626097493198047526490655623) (44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19875935422277965597208790605169562570054916174043094636444141935438048290513944808386575492299426684849199070738439521009402089948930613060346000179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((284710194784927801207627809949207839254353458529692180887804939381638264079758016185658336082188239877603126249009183967643469120162003912 : Int) * 19875935422277965597208790605169562570054916174043094636444141935438048290513944808386575492299426684849199070738439521009402089948930613060346000179200000000000 + (116526091693130490572884542702559708356013706100716651768961245048443569986072982323851271936520653113327022356980818870338918900147343350103 : Int) * 5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875) * (918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000 : Int) = (48374924935204472021415317711201237665505052302559472594577116848578269829401716903238912011358088747035484882836086849621581045499012899374433994683510122671181 : Int) * 5404459503293066701718395613989248671893393662720603122887835811445816435534699544677843864898585415357361263321088480139133707396044921875 * 19875935422277965597208790605169562570054916174043094636444141935438048290513944808386575492299426684849199070738439521009402089948930613060346000179200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))))) = N3.frac (48374924935204472021415317711201237665505052302559472594577116848578269829401716903238912011358088747035484882836086849621581045499012899374433994683510122671181) (918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158987421239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((48374924935204472021415317711201237665505052302559472594577116848578269829401716903238912011358088747035484882836086849621581045499012899374433994683510122671181 : Int) * 1158987421239 + (1 : Int) * 918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000) * (918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000 : Int) = (48374924935996774163510682004745415881225113337785706115382275924356786271390065628713585566731398366424367373395999563138682079971799665984772000330870122671181 : Int) * 918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000 * 1158987421239 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))))) + ((q11EdgeS001G010082F00LogUp - q11EdgeS001G010082F00LogDown) / q11EdgeS001G010082F00LogDown)) = N3.frac (48374924935996774163510682004745415881225113337785706115382275924356786271390065628713585566731398366424367373395999563138682079971799665984772000330870122671181) (918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G010082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((48374924935996774163510682004745415881225113337785706115382275924356786271390065628713585566731398366424367373395999563138682079971799665984772000330870122671181 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000) * (44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 : Int) = (95598632849100016931914040469275390550558387603894749397697766738519837056435537817216305829410095183182845323481761777694033889005476503589503663289285009986964047082617 : Int) * 918268216509242010591046125958833790736537127240790972203719357417237831021744250147459787744233512840032997068115905870634376555640594323387985208279040000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))))) + ((q11EdgeS001G010082F00LogUp - q11EdgeS001G010082F00LogDown) / q11EdgeS001G010082F00LogDown)) + ((q11EdgeS001G010082F00LogK : Rat) * L2.hi)) = N3.frac (95598632849100016931914040469275390550558387603894749397697766738519837056435537817216305829410095183182845323481761777694033889005476503589503663289285009986964047082617) (44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344293091798 : Int) * 44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 ≤ (95598632849061330303221795361095841645459377293405528111315421186703083736999428157050164573787454268311989884969695293333261579852050617464427626097493198047526490655623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25444716742339921550562043119104500938321289417728001943887648505340661749080586892345903732884503207780858828824301480604245536154235102732928822419796751244898177384448 rfl
  have hInt114 : (95598632849061330303221795361095841645459377293405528111315421186703083736999428157050164573787454268311989884969695293333261579852050617464427626097493198047526490655623 : Int) * 1099511627776 < ((2344293091798 : Int)+1) * 44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19392598516900410997828880999979180249986187498326244745747085743547904218778019071885531215564398786361377356142295485735323631601653291963750142828203248755101822615551 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))))) + ((q11EdgeS001G010082F00LogK : Rat) * L2.lo))) = N3.frac (2344293091798) 1099511627776 := root129_rdn_cert (2344293091798 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344293091800 : Int)-1) * 44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 < (95598632849100016931914040469275390550558387603894749397697766738519837056435537817216305829410095183182845323481761777694033889005476503589503663289285009986964047082617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23143799569675714044640147718832192682624675994595175241204310577100326663334139498512893494027709233623122280904112992054276948755913492554780908811255948196921623969791 rfl
  have hInt118 : (95598632849100016931914040469275390550558387603894749397697766738519837056435537817216305829410095183182845323481761777694033889005476503589503663289285009986964047082617 : Int) * 1099511627776 ≤ (2344293091800 : Int) * 44837315259240332548390924119083681188307476916054246689634734248888565967858605964231434948448901994142236184966596966339569167755888394696678965248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21693515689564618503750776400251488505682800921459071448430423671788239304524466465718541454421192760519113904062483974285292218999974902141898056436744051803078376030208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))))) + ((q11EdgeS001G010082F00LogUp - q11EdgeS001G010082F00LogDown) / q11EdgeS001G010082F00LogDown)) + ((q11EdgeS001G010082F00LogK : Rat) * L2.hi))) = N3.frac (2344293091800) 1099511627776 := root129_rup_cert (2344293091800 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G010082F00LogPositive.lo = N3.frac (1172146545899) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G010082F00LogPositive.hi = N3.frac (293036636475) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344293091798 : Int) * 549755813888 = (1172146545899 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))))) + ((q11EdgeS001G010082F00LogK : Rat) * L2.lo))) = q11EdgeS001G010082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344293091800 : Int) * 137438953472 = (293036636475 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F00LogY * q11EdgeS001G010082F00LogP6) / ((1 : Rat) - (q11EdgeS001G010082F00LogY ^ 2))))) + ((q11EdgeS001G010082F00LogUp - q11EdgeS001G010082F00LogDown) / q11EdgeS001G010082F00LogDown)) + ((q11EdgeS001G010082F00LogK : Rat) * L2.hi))) = q11EdgeS001G010082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G010082F00LogValue : QI := ⟨((1172146545899 : Rat) / 549755813888), ((293036636475 : Rat) / 137438953472)⟩
theorem q11EdgeS001G010082F00LogValue_exact : logI q11EdgeS001G010082F00LogArgument = q11EdgeS001G010082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082F00LogArgument q11EdgeS001G010082F00LogK q11EdgeS001G010082F00LogPositive q11EdgeS001G010082F00LogValue q11EdgeS001G010082F00LogK_exact q11EdgeS001G010082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F00LogArgument = N3.frac (825985359810777793528221814962234738366601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (825985359810777793528221814962234738366601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825985359810777793528221814962234738366600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F00LogPositive.lo = N3.frac (1172146545899) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G010082F00LogPositive.hi = N3.frac (293036636475) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G010082F00LogValue.lo = N3.frac (1172146545899) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G010082F00LogValue.hi = N3.frac (293036636475) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172146545899 : Int) * 549755813888 = (1172146545899 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G010082F00LogPositive.lo = q11EdgeS001G010082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (293036636475 : Int) * 137438953472 = (293036636475 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G010082F00LogPositive.hi = q11EdgeS001G010082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082F00AtanMagnitude : Rat := ((908414159849646917949 : Rat) / 27732183387500000000)
def q11EdgeS001G010082F00AtanReduced : Rat := ((27732183387500000000 : Rat) / 908414159849646917949)
def q11EdgeS001G010082F00AtanRatio : Rat := ((27732183387500000000 : Rat) / 908414159849646917949)
def q11EdgeS001G010082F00AtanDown : Rat := ((4195753909 : Rat) / 137438953472)
def q11EdgeS001G010082F00AtanUp : Rat := ((33566031273 : Rat) / 1099511627776)
def q11EdgeS001G010082F00AtanIndex : Nat := 0
theorem q11EdgeS001G010082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082F00AtanArgument = q11EdgeS001G010082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082F00AtanArgument = N3.frac (908414159849646917949) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (908414159849646917949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908414159849646917949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082F00AtanMagnitude = N3.frac (908414159849646917949) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908414159849646917949 : Int) * 27732183387500000000 = (908414159849646917949 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082F00AtanArgument = q11EdgeS001G010082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082F00AtanMagnitude = q11EdgeS001G010082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G010082F00AtanMagnitude = N3.frac (908414159849646917949) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (908414159849646917949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880681976462146917948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (908414159849646917949 : Int) = (27732183387500000000 : Int) * 1 * (908414159849646917949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082F00AtanMagnitude) = N3.frac (27732183387500000000) (908414159849646917949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082F00AtanReduced = N3.frac (27732183387500000000) (908414159849646917949) := rfl
  have hInt14 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 908414159849646917949 = (27732183387500000000 : Int) * 908414159849646917949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082F00AtanMagnitude) = q11EdgeS001G010082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082F00AtanIndex_exact : atIdx q11EdgeS001G010082F00AtanReduced = q11EdgeS001G010082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G010082F00AtanReduced = N3.frac (27732183387500000000) (908414159849646917949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908414159849646917949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908414159849646917948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 908414159849646917949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686556692749646917948 rfl
  have hBridge13 : q11EdgeS001G010082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082F00AtanIndex]
theorem q11EdgeS001G010082F00AtanRatio_exact : (q11EdgeS001G010082F00AtanReduced - (q11EdgeS001G010082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082F00AtanReduced * ((q11EdgeS001G010082F00AtanIndex : Rat) / 4)) = q11EdgeS001G010082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G010082F00AtanReduced = N3.frac (27732183387500000000) (908414159849646917949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 908414159849646917949) * (908414159849646917949 : Int) = (27732183387500000000 : Int) * 908414159849646917949 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082F00AtanReduced - ((q11EdgeS001G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (908414159849646917949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908414159849646917949 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082F00AtanReduced * ((q11EdgeS001G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082F00AtanReduced * ((q11EdgeS001G010082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (908414159849646917949 : Int) = (27732183387500000000 : Int) * 908414159849646917949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F00AtanReduced - ((q11EdgeS001G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F00AtanReduced * ((q11EdgeS001G010082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (908414159849646917949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082F00AtanRatio = N3.frac (27732183387500000000) (908414159849646917949) := rfl
  have hInt35 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908414159849646917949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 908414159849646917949 = (27732183387500000000 : Int) * 908414159849646917949 := rfl
  have hBridge38 : ((q11EdgeS001G010082F00AtanReduced - ((q11EdgeS001G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F00AtanReduced * ((q11EdgeS001G010082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082F00AtanDown_exact : rdn q11EdgeS001G010082F00AtanRatio = q11EdgeS001G010082F00AtanDown := by
  have hBridge1 : q11EdgeS001G010082F00AtanRatio = N3.frac (27732183387500000000) (908414159849646917949) := rfl
  have hInt2 : 0 < (908414159849646917949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33566031272 : Int) * 908414159849646917949 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731815505165447898872 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((33566031272 : Int)+1) * 908414159849646917949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176598654684199019076 rfl
  have hBridge5 : (rdn q11EdgeS001G010082F00AtanRatio) = N3.frac (33566031272) 1099511627776 := root129_rdn_cert (33566031272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33566031272 : Int) * 137438953472 = (4195753909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082F00AtanRatio) = q11EdgeS001G010082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082F00AtanUp_exact : rup q11EdgeS001G010082F00AtanRatio = q11EdgeS001G010082F00AtanUp := by
  have hBridge1 : q11EdgeS001G010082F00AtanRatio = N3.frac (27732183387500000000) (908414159849646917949) := rfl
  have hInt2 : 0 < (908414159849646917949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33566031273 : Int)-1) * 908414159849646917949 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731815505165447898871 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (33566031273 : Int) * 908414159849646917949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176598654684199019077 rfl
  have hBridge5 : (rup q11EdgeS001G010082F00AtanRatio) = N3.frac (33566031273) 1099511627776 := root129_rup_cert (33566031273 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F00AtanUp = N3.frac (33566031273) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33566031273 : Int) * 1099511627776 = (33566031273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082F00AtanRatio) = q11EdgeS001G010082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082F00AtanH0 : Rat := ((8330417603081412084098123498712507825469987126193295115816926696344271818301993645317503680516286625183645518065277 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G010082F00AtanH1 : Rat := ((146966362648008227355456037856150938341450797426664394966713062303331858172349344656408842843 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G010082F00AtanH2 : Rat := ((4667703698258807553088432566092077403288476826907307845909206539505677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G010082F00AtanH3 : Rat := ((35298794586487252993097361803217864991756632079 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G010082F00AtanH4 : Rat := ((207625686088480390380095 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G010082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F00AtanP1 : Rat := ((17604350864888780281 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G010082F00AtanP2 : Rat := ((309913169374110346312246955955894438961 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G010082F00AtanP3 : Rat := ((5455820171311542528095266300583926375671750095370094928041 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G010082F00AtanP4 : Rat := ((96046172551506007102590386479658689173472174920073462659745405946564954759521 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G010082F00AtanP5 : Rat := ((1690830520826361804866979202827101642699411978981844650688704819878813028438541500052063361805401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G010082F00AtanP6 : Rat := ((29765973741689909258910034931496658989781039956894931693879728873412000425824440456703465594028090083551672968097681 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G010082F00AtanH6_exact : hsum (-q11EdgeS001G010082F00AtanDown ^ 2) 6 0 = q11EdgeS001G010082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge8 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (-17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082F00AtanH5_exact : hsum (-q11EdgeS001G010082F00AtanDown ^ 2) 5 1 = q11EdgeS001G010082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge8 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (-17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17604350864888780281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH6)) = q11EdgeS001G010082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F00AtanDown ^ 2) 5 0 q11EdgeS001G010082F00AtanH6 q11EdgeS001G010082F00AtanH5 q11EdgeS001G010082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_64ba3e83c8391a6a : q11EdgeS001G010082F00AtanH4 = N3.frac (207625686088480390380095) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanH4_exact : hsum (-q11EdgeS001G010082F00AtanDown ^ 2) 4 2 = q11EdgeS001G010082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge8 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (-17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F00AtanH4 = N3.frac (207625686088480390380095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_64ba3e83c8391a6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17604350864888780281 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-17604350864888780281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH5) = N3.frac (-17604350864888780281) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-17604350864888780281 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207625686088480390380095 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH5)) = N3.frac (207625686088480390380095) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207625686088480390380095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207625686088480390380095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH5)) = q11EdgeS001G010082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F00AtanDown ^ 2) 4 1 q11EdgeS001G010082F00AtanH5 q11EdgeS001G010082F00AtanH4 q11EdgeS001G010082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b013acd6df37fd44 : q11EdgeS001G010082F00AtanH3 = N3.frac (35298794586487252993097361803217864991756632079) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanH3_exact : hsum (-q11EdgeS001G010082F00AtanDown ^ 2) 3 3 = q11EdgeS001G010082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge8 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (-17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F00AtanH3 = N3.frac (35298794586487252993097361803217864991756632079) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b013acd6df37fd44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F00AtanH4 = N3.frac (207625686088480390380095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_64ba3e83c8391a6a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17604350864888780281 : Int) * (207625686088480390380095 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3655115426464866156459420093877090530906695 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH4) = N3.frac (-3655115426464866156459420093877090530906695) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3655115426464866156459420093877090530906695 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35298794586487252993097361803217864991756632079 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH4)) = N3.frac (35298794586487252993097361803217864991756632079) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35298794586487252993097361803217864991756632079 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35298794586487252993097361803217864991756632079 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH4)) = q11EdgeS001G010082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F00AtanDown ^ 2) 3 2 q11EdgeS001G010082F00AtanH4 q11EdgeS001G010082F00AtanH3 q11EdgeS001G010082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_72c342ad0b3ffc58 : q11EdgeS001G010082F00AtanH2 = N3.frac (4667703698258807553088432566092077403288476826907307845909206539505677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanH2_exact : hsum (-q11EdgeS001G010082F00AtanDown ^ 2) 2 4 = q11EdgeS001G010082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge8 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (-17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F00AtanH2 = N3.frac (4667703698258807553088432566092077403288476826907307845909206539505677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_72c342ad0b3ffc58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F00AtanH3 = N3.frac (35298794586487252993097361803217864991756632079) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b013acd6df37fd44
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17604350864888780281 : Int) * (35298794586487252993097361803217864991756632079 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-621412365008158267525559546814722183831688859569267288398787234199 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH3) = N3.frac (-621412365008158267525559546814722183831688859569267288398787234199) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-621412365008158267525559546814722183831688859569267288398787234199 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667703698258807553088432566092077403288476826907307845909206539505677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH3)) = N3.frac (4667703698258807553088432566092077403288476826907307845909206539505677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667703698258807553088432566092077403288476826907307845909206539505677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667703698258807553088432566092077403288476826907307845909206539505677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH3)) = q11EdgeS001G010082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F00AtanDown ^ 2) 2 3 q11EdgeS001G010082F00AtanH3 q11EdgeS001G010082F00AtanH2 q11EdgeS001G010082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6c4e0cedfb869ad9 : q11EdgeS001G010082F00AtanH1 = N3.frac (146966362648008227355456037856150938341450797426664394966713062303331858172349344656408842843) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanH1_exact : hsum (-q11EdgeS001G010082F00AtanDown ^ 2) 1 5 = q11EdgeS001G010082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge8 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (-17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F00AtanH1 = N3.frac (146966362648008227355456037856150938341450797426664394966713062303331858172349344656408842843) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6c4e0cedfb869ad9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F00AtanH2 = N3.frac (4667703698258807553088432566092077403288476826907307845909206539505677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_72c342ad0b3ffc58
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17604350864888780281 : Int) * (4667703698258807553088432566092077403288476826907307845909206539505677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-82171893637486997047385275901047659452077241095378126083326384437541904316523821205155237 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH2) = N3.frac (-82171893637486997047385275901047659452077241095378126083326384437541904316523821205155237) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-82171893637486997047385275901047659452077241095378126083326384437541904316523821205155237 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146966362648008227355456037856150938341450797426664394966713062303331858172349344656408842843 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH2)) = N3.frac (146966362648008227355456037856150938341450797426664394966713062303331858172349344656408842843) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146966362648008227355456037856150938341450797426664394966713062303331858172349344656408842843 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146966362648008227355456037856150938341450797426664394966713062303331858172349344656408842843 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH2)) = q11EdgeS001G010082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F00AtanDown ^ 2) 1 4 q11EdgeS001G010082F00AtanH2 q11EdgeS001G010082F00AtanH1 q11EdgeS001G010082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f814a7684567671 : q11EdgeS001G010082F00AtanH0 = N3.frac (8330417603081412084098123498712507825469987126193295115816926696344271818301993645317503680516286625183645518065277) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanH0_exact : hsum (-q11EdgeS001G010082F00AtanDown ^ 2) 0 6 = q11EdgeS001G010082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge8 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (-17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F00AtanH0 = N3.frac (8330417603081412084098123498712507825469987126193295115816926696344271818301993645317503680516286625183645518065277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2f814a7684567671
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F00AtanH1 = N3.frac (146966362648008227355456037856150938341450797426664394966713062303331858172349344656408842843) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6c4e0cedfb869ad9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17604350864888780281 : Int) * (146966362648008227355456037856150938341450797426664394966713062303331858172349344656408842843 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-2587247413392021770215975591546241583314666541249116631854837207450956248655449442654557592614296166144886378883 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH1) = N3.frac (-2587247413392021770215975591546241583314666541249116631854837207450956248655449442654557592614296166144886378883) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-2587247413392021770215975591546241583314666541249116631854837207450956248655449442654557592614296166144886378883 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8330417603081412084098123498712507825469987126193295115816926696344271818301993645317503680516286625183645518065277 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH1)) = N3.frac (8330417603081412084098123498712507825469987126193295115816926696344271818301993645317503680516286625183645518065277) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8330417603081412084098123498712507825469987126193295115816926696344271818301993645317503680516286625183645518065277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8330417603081412084098123498712507825469987126193295115816926696344271818301993645317503680516286625183645518065277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F00AtanDown ^ 2)) * q11EdgeS001G010082F00AtanH1)) = q11EdgeS001G010082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F00AtanDown ^ 2) 0 5 q11EdgeS001G010082F00AtanH1 q11EdgeS001G010082F00AtanH0 q11EdgeS001G010082F00AtanH1_exact hBridge33
theorem q11EdgeS001G010082F00AtanP0_exact : (q11EdgeS001G010082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d9adeb099e35e09 : q11EdgeS001G010082F00AtanP1 = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanP1_exact : (q11EdgeS001G010082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G010082F00AtanP1 = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8d9adeb099e35e09
  have hBridge2 : q11EdgeS001G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge10 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17604350864888780281 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F00AtanP0 * (q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17604350864888780281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (17604350864888780281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F00AtanP0 * (q11EdgeS001G010082F00AtanDown ^ 2)) = q11EdgeS001G010082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00AtanDown ^ 2) 0 q11EdgeS001G010082F00AtanP0 q11EdgeS001G010082F00AtanP1 q11EdgeS001G010082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_10e8527784390818 : q11EdgeS001G010082F00AtanP2 = N3.frac (309913169374110346312246955955894438961) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanP2_exact : (q11EdgeS001G010082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G010082F00AtanP2 = N3.frac (309913169374110346312246955955894438961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_10e8527784390818
  have hBridge2 : q11EdgeS001G010082F00AtanP1 = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8d9adeb099e35e09
  have hBridge3 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge10 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17604350864888780281 : Int) * (17604350864888780281 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (309913169374110346312246955955894438961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F00AtanP1 * (q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (309913169374110346312246955955894438961) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309913169374110346312246955955894438961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (309913169374110346312246955955894438961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F00AtanP1 * (q11EdgeS001G010082F00AtanDown ^ 2)) = q11EdgeS001G010082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00AtanDown ^ 2) 1 q11EdgeS001G010082F00AtanP1 q11EdgeS001G010082F00AtanP2 q11EdgeS001G010082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce3da56acbc86a33 : q11EdgeS001G010082F00AtanP3 = N3.frac (5455820171311542528095266300583926375671750095370094928041) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanP3_exact : (q11EdgeS001G010082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G010082F00AtanP3 = N3.frac (5455820171311542528095266300583926375671750095370094928041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ce3da56acbc86a33
  have hBridge2 : q11EdgeS001G010082F00AtanP2 = N3.frac (309913169374110346312246955955894438961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_10e8527784390818
  have hBridge3 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge10 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309913169374110346312246955955894438961 : Int) * (17604350864888780281 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5455820171311542528095266300583926375671750095370094928041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F00AtanP2 * (q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (5455820171311542528095266300583926375671750095370094928041) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5455820171311542528095266300583926375671750095370094928041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5455820171311542528095266300583926375671750095370094928041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F00AtanP2 * (q11EdgeS001G010082F00AtanDown ^ 2)) = q11EdgeS001G010082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00AtanDown ^ 2) 2 q11EdgeS001G010082F00AtanP2 q11EdgeS001G010082F00AtanP3 q11EdgeS001G010082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4cd38e882a9ee24e : q11EdgeS001G010082F00AtanP4 = N3.frac (96046172551506007102590386479658689173472174920073462659745405946564954759521) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanP4_exact : (q11EdgeS001G010082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G010082F00AtanP4 = N3.frac (96046172551506007102590386479658689173472174920073462659745405946564954759521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4cd38e882a9ee24e
  have hBridge2 : q11EdgeS001G010082F00AtanP3 = N3.frac (5455820171311542528095266300583926375671750095370094928041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ce3da56acbc86a33
  have hBridge3 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge10 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5455820171311542528095266300583926375671750095370094928041 : Int) * (17604350864888780281 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (96046172551506007102590386479658689173472174920073462659745405946564954759521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F00AtanP3 * (q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (96046172551506007102590386479658689173472174920073462659745405946564954759521) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96046172551506007102590386479658689173472174920073462659745405946564954759521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (96046172551506007102590386479658689173472174920073462659745405946564954759521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F00AtanP3 * (q11EdgeS001G010082F00AtanDown ^ 2)) = q11EdgeS001G010082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00AtanDown ^ 2) 3 q11EdgeS001G010082F00AtanP3 q11EdgeS001G010082F00AtanP4 q11EdgeS001G010082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1cd95e5ec5a01f54 : q11EdgeS001G010082F00AtanP5 = N3.frac (1690830520826361804866979202827101642699411978981844650688704819878813028438541500052063361805401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanP5_exact : (q11EdgeS001G010082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G010082F00AtanP5 = N3.frac (1690830520826361804866979202827101642699411978981844650688704819878813028438541500052063361805401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1cd95e5ec5a01f54
  have hBridge2 : q11EdgeS001G010082F00AtanP4 = N3.frac (96046172551506007102590386479658689173472174920073462659745405946564954759521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4cd38e882a9ee24e
  have hBridge3 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge10 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96046172551506007102590386479658689173472174920073462659745405946564954759521 : Int) * (17604350864888780281 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1690830520826361804866979202827101642699411978981844650688704819878813028438541500052063361805401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F00AtanP4 * (q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (1690830520826361804866979202827101642699411978981844650688704819878813028438541500052063361805401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1690830520826361804866979202827101642699411978981844650688704819878813028438541500052063361805401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1690830520826361804866979202827101642699411978981844650688704819878813028438541500052063361805401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F00AtanP4 * (q11EdgeS001G010082F00AtanDown ^ 2)) = q11EdgeS001G010082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00AtanDown ^ 2) 4 q11EdgeS001G010082F00AtanP4 q11EdgeS001G010082F00AtanP5 q11EdgeS001G010082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e6038926a7dadea0 : q11EdgeS001G010082F00AtanP6 = N3.frac (29765973741689909258910034931496658989781039956894931693879728873412000425824440456703465594028090083551672968097681) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanP6_exact : (q11EdgeS001G010082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G010082F00AtanP6 = N3.frac (29765973741689909258910034931496658989781039956894931693879728873412000425824440456703465594028090083551672968097681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e6038926a7dadea0
  have hBridge2 : q11EdgeS001G010082F00AtanP5 = N3.frac (1690830520826361804866979202827101642699411978981844650688704819878813028438541500052063361805401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1cd95e5ec5a01f54
  have hBridge3 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4195753909 : Int) * (4195753909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17604350864888780281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F00AtanDown ^ 2) = (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanDown) := pow_two q11EdgeS001G010082F00AtanDown
  have hBridge10 : (q11EdgeS001G010082F00AtanDown ^ 2) = N3.frac (17604350864888780281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1690830520826361804866979202827101642699411978981844650688704819878813028438541500052063361805401 : Int) * (17604350864888780281 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (29765973741689909258910034931496658989781039956894931693879728873412000425824440456703465594028090083551672968097681 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F00AtanP5 * (q11EdgeS001G010082F00AtanDown ^ 2)) = N3.frac (29765973741689909258910034931496658989781039956894931693879728873412000425824440456703465594028090083551672968097681) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29765973741689909258910034931496658989781039956894931693879728873412000425824440456703465594028090083551672968097681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (29765973741689909258910034931496658989781039956894931693879728873412000425824440456703465594028090083551672968097681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F00AtanP5 * (q11EdgeS001G010082F00AtanDown ^ 2)) = q11EdgeS001G010082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F00AtanDown ^ 2) 5 q11EdgeS001G010082F00AtanP5 q11EdgeS001G010082F00AtanP6 q11EdgeS001G010082F00AtanP5_exact hBridge19
def q11EdgeS001G010082F00AtanSeries : QI := ⟨((8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Rat) / (45045 * 2 ^ 481)), ((8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G010082F00AtanShifted : QI := ⟨((8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Rat) / (45045 * 2 ^ 481)), ((8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G010082F00AtanPositive : QI := ⟨((8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G010082F00AtanValue : QI := ⟨((1693553216551 : Rat) / 1099511627776), ((1693553216553 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_71e94f652216e52f : q11EdgeS001G010082F00AtanSeries.lo = N3.frac (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_732bb8501ed4f5e1 : q11EdgeS001G010082F00AtanSeries.hi = N3.frac (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanSeries_exact : atser q11EdgeS001G010082F00AtanRatio = q11EdgeS001G010082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082F00AtanRatio q11EdgeS001G010082F00AtanDown q11EdgeS001G010082F00AtanUp q11EdgeS001G010082F00AtanH0 q11EdgeS001G010082F00AtanP6 q11EdgeS001G010082F00AtanSeries
    q11EdgeS001G010082F00AtanDown_exact q11EdgeS001G010082F00AtanUp_exact q11EdgeS001G010082F00AtanH0_exact q11EdgeS001G010082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F00AtanDown = N3.frac (4195753909) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G010082F00AtanUp = N3.frac (33566031273) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082F00AtanH0 = N3.frac (8330417603081412084098123498712507825469987126193295115816926696344271818301993645317503680516286625183645518065277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2f814a7684567671
  have hBridge7 : q11EdgeS001G010082F00AtanP6 = N3.frac (29765973741689909258910034931496658989781039956894931693879728873412000425824440456703465594028090083551672968097681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e6038926a7dadea0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4195753909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4195753909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4195753909 : Int) * (8330417603081412084098123498712507825469987126193295115816926696344271818301993645317503680516286625183645518065277 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (34952382221731245197094538409287761175908788246905194271779477914552934491399127579834075613648096745778698525292716089917793 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanH0) = N3.frac (34952382221731245197094538409287761175908788246905194271779477914552934491399127579834075613648096745778698525292716089917793) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4195753909 : Int) * (29765973741689909258910034931496658989781039956894931693879728873412000425824440456703465594028090083551672968097681 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (124890700681886793038927072143153654176813789453227101156883863796478566954162560593951311019990366023866068459385477349585029 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanP6) = N3.frac (124890700681886793038927072143153654176813789453227101156883863796478566954162560593951311019990366023866068459385477349585029) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (124890700681886793038927072143153654176813789453227101156883863796478566954162560593951311019990366023866068459385477349585029 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (124890700681886793038927072143153654176813789453227101156883863796478566954162560593951311019990366023866068459385477349585029 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanP6) / (13 : Rat)) = N3.frac (124890700681886793038927072143153654176813789453227101156883863796478566954162560593951311019990366023866068459385477349585029) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((34952382221731245197094538409287761175908788246905194271779477914552934491399127579834075613648096745778698525292716089917793 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (124890700681886793038927072143153654176813789453227101156883863796478566954162560593951311019990366023866068459385477349585029 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanH0) - ((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanP6) / (13 : Rat))) = N3.frac (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((34952382221731245197094538409287761175908788246905194271779477914552934491399127579834075613648096745778698525292716089917793 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (124890700681886793038927072143153654176813789453227101156883863796478566954162560593951311019990366023866068459385477349585029 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8583013831618329804771538819459795604765871634216891894984832246333892951074512726633397095728155814193876854054947226942282980278088896533312157741 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanH0) + ((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanP6) / (13 : Rat))) = N3.frac (8583013831618329804771538819459795604765871634216891894984832246333892951074512726633397095728155814193876854054947226942282980278088896533312157741) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33566031273 : Int) * 137438953472 - (4195753909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G010082F00AtanUp - q11EdgeS001G010082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8583013831618329804771538819459795604765871634216891894984832246333892951074512726633397095728155814193876854054947226942282980278088896533312157741 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanH0) + ((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F00AtanUp - q11EdgeS001G010082F00AtanDown)) = N3.frac (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082F00AtanSeries.lo = N3.frac (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_71e94f652216e52f
  have hBridge52 : q11EdgeS001G010082F00AtanSeries.hi = N3.frac (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_732bb8501ed4f5e1
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanH0) - ((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanP6) / (13 : Rat))) = q11EdgeS001G010082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanH0) + ((q11EdgeS001G010082F00AtanDown * q11EdgeS001G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F00AtanUp - q11EdgeS001G010082F00AtanDown)) = q11EdgeS001G010082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e8ac17691d3633ad : q11EdgeS001G010082F00AtanShifted.lo = N3.frac (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d831fde107f06e9f : q11EdgeS001G010082F00AtanShifted.hi = N3.frac (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanShifted_exact : atanS q11EdgeS001G010082F00AtanReduced = q11EdgeS001G010082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082F00AtanReduced q11EdgeS001G010082F00AtanRatio q11EdgeS001G010082F00AtanIndex q11EdgeS001G010082F00AtanSeries q11EdgeS001G010082F00AtanShifted
    q11EdgeS001G010082F00AtanIndex_exact q11EdgeS001G010082F00AtanRatio_exact q11EdgeS001G010082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F00AtanSeries.lo = N3.frac (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_71e94f652216e52f
  have hBridge5 : q11EdgeS001G010082F00AtanSeries.hi = N3.frac (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_732bb8501ed4f5e1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082F00AtanSeries.lo) = N3.frac (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082F00AtanSeries.hi) = N3.frac (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082F00AtanShifted.lo = N3.frac (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8ac17691d3633ad
  have hBridge17 : q11EdgeS001G010082F00AtanShifted.hi = N3.frac (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d831fde107f06e9f
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082F00AtanSeries.lo) = q11EdgeS001G010082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082F00AtanSeries.hi) = q11EdgeS001G010082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6341a3337085c4bd : q11EdgeS001G010082F00AtanPositive.lo = N3.frac (8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e997bc1aa4516901 : q11EdgeS001G010082F00AtanPositive.hi = N3.frac (8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F00AtanPositive_exact : atanP q11EdgeS001G010082F00AtanMagnitude = q11EdgeS001G010082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082F00AtanMagnitude q11EdgeS001G010082F00AtanReduced q11EdgeS001G010082F00AtanShifted q11EdgeS001G010082F00AtanPositive
    q11EdgeS001G010082F00AtanReduced_exact q11EdgeS001G010082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F00AtanMagnitude = N3.frac (908414159849646917949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (908414159849646917949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880681976462146917948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082F00AtanShifted.lo = N3.frac (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8ac17691d3633ad
  have hBridge24 : q11EdgeS001G010082F00AtanShifted.hi = N3.frac (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d831fde107f06e9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8583013831874114573020723291216001002627708854919702637892334137157172060622105669860490919604939219501700915075920256518488136411026913176757057581 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F00AtanShifted.hi) = N3.frac (8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8583013831618329803906046263734320129006107024264837071539512685423029140057307550523800626735809269277794268686413990396891125854547538500687906771 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F00AtanShifted.lo) = N3.frac (8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082F00AtanPositive.lo = N3.frac (8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6341a3337085c4bd
  have hBridge46 : q11EdgeS001G010082F00AtanPositive.hi = N3.frac (8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e997bc1aa4516901
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F00AtanShifted.hi) = q11EdgeS001G010082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F00AtanShifted.lo) = q11EdgeS001G010082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082F00AtanValue_exact : atanI q11EdgeS001G010082F00AtanArgument = q11EdgeS001G010082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082F00AtanArgument q11EdgeS001G010082F00AtanMagnitude q11EdgeS001G010082F00AtanPositive q11EdgeS001G010082F00AtanValue
    q11EdgeS001G010082F00AtanMagnitude_exact q11EdgeS001G010082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F00AtanArgument = N3.frac (908414159849646917949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (908414159849646917949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908414159849646917949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F00AtanPositive.lo = N3.frac (8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6341a3337085c4bd
  have hBridge10 : q11EdgeS001G010082F00AtanPositive.hi = N3.frac (8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e997bc1aa4516901
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1693553216551 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4981258315183232962812326324513319774824085932854119550992941436806542473225088321922922254368675894822735899187499927153105576717075693777287737393967892858404864 rfl
  have hInt13 : (8262350406902236628174061381496319148414064399519379531639516324016742587137835434574162442504204196351662557958305364614815591140892373944204232087254135455981639 : Int) * 1099511627776 < ((1693553216551 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 382937067849904170312370300854156735889323618245414502445272874652993887520774347385518465712462557359820410030478028791926698081261892115269062606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G010082F00AtanPositive.lo) = N3.frac (1693553216551) 1099511627776 := root129_rdn_cert (1693553216551 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1693553216553 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4981258362823903391596591880867564466445643466153835821828310755285053103289082235135010732950580417294708591836254247338680317247454089701543643411404597911093247 rfl
  have hInt17 : (8262350406907115335497533760455431689121603811117874964088423746751910646972683940963779198802660261983664406761147623536067671136622144374946947759837437154975673 : Int) * 1099511627776 ≤ (1693553216553 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 382937020209233741528104744499912044267766084945698231609903556174483257456780434173429987130558034887847717381723708606351957550883496191013156588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G010082F00AtanPositive.hi) = N3.frac (1693553216553) 1099511627776 := root129_rup_cert (1693553216553 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082F00AtanValue.lo = N3.frac (1693553216551) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G010082F00AtanValue.hi = N3.frac (1693553216553) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693553216551 : Int) * 1099511627776 = (1693553216551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082F00AtanPositive.lo) = q11EdgeS001G010082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693553216553 : Int) * 1099511627776 = (1693553216553 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082F00AtanPositive.hi) = q11EdgeS001G010082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082F00 : EV := ⟨⟨((180446640983 : Rat) / 549755813888), ((180446640985 : Rat) / 549755813888)⟩, ⟨((1172146545899 : Rat) / 1099511627776), ((293036636475 : Rat) / 274877906944)⟩, ⟨((1693553216551 : Rat) / 1099511627776), ((1693553216553 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G010082F00AtU_exact : edge q11EdgeS001G010082F00U q11EdgeS001G010082Y = q11EdgeS001G010082F00 := by
  refine q11Edge082_exact q11EdgeS001G010082F00U q11EdgeS001G010082Y q11EdgeS001G010082F00LogArgument q11EdgeS001G010082F00AtanArgument q11EdgeS001G010082F00LogValue q11EdgeS001G010082F00AtanValue q11EdgeS001G010082F00
    q11EdgeS001G010082F00LogArgument_exact q11EdgeS001G010082F00AtanArgument_exact q11EdgeS001G010082F00LogValue_exact q11EdgeS001G010082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F00U = N3.frac (908414159849646917949) (312969296311169005000) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (312969296311169005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312969296311169004999 rfl
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (908414159849646917949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908414159849646917949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082F00LogValue.lo = N3.frac (1172146545899) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G010082F00LogValue.hi = N3.frac (293036636475) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172146545899 : Int) * (1099511627776 : Int) = (1172146545899 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.lo) = N3.frac (1172146545899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (293036636475 : Int) * (274877906944 : Int) = (293036636475 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.hi) = N3.frac (293036636475) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082F00AtanValue.lo = N3.frac (1693553216551) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G010082F00AtanValue.hi = N3.frac (1693553216553) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172146545899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72634918123 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.lo) - (1 : Rat)) = N3.frac (72634918123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908414159849646917949 : Int) * (72634918123 : Int) * (344113380431002704896988282880000 : Int) = (65982588122452937875684914089727 : Int) * 312969296311169005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.lo) - (1 : Rat))) = N3.frac (65982588122452937875684914089727) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (1693553216551 : Int) * (2150708627693766905606176768 : Int) = (293537052361767701540703125 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082F00AtanValue.lo) = N3.frac (293537052361767701540703125) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((65982588122452937875684914089727 : Int) * 2150708627693766905606176768 + (293537052361767701540703125 : Int) * 344113380431002704896988282880000) * (344113380431002704896988282880000 : Int) = (112948516500335770122197414089727 : Int) * 344113380431002704896988282880000 * 2150708627693766905606176768 := rfl
  have hBridge57 : ((q11EdgeS001G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F00AtanValue.lo)) = N3.frac (112948516500335770122197414089727) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((293036636475 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18158729531 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.hi) - (1 : Rat)) = N3.frac (18158729531) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86028345107750676224247070720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908414159849646917949 : Int) * (18158729531 : Int) * (86028345107750676224247070720000 : Int) = (16495647030840338008883640251919 : Int) * 312969296311169005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.hi) - (1 : Rat))) = N3.frac (16495647030840338008883640251919) (86028345107750676224247070720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (1693553216553 : Int) * (2150708627693766905606176768 : Int) = (293537052362114353833046875 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082F00AtanValue.hi) = N3.frac (293537052362114353833046875) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86028345107750676224247070720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86028345107750676224247070720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((16495647030840338008883640251919 : Int) * 2150708627693766905606176768 + (293537052362114353833046875 : Int) * 86028345107750676224247070720000) * (86028345107750676224247070720000 : Int) = (28237129125324912162205515251919 : Int) * 86028345107750676224247070720000 * 2150708627693766905606176768 := rfl
  have hBridge77 : ((q11EdgeS001G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F00AtanValue.hi)) = N3.frac (28237129125324912162205515251919) (86028345107750676224247070720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344113380431002704896988282880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (360893281966 : Int) * 344113380431002704896988282880000 ≤ (112948516500335770122197414089727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9291671118343838203640547377152 rfl
  have hInt80 : (112948516500335770122197414089727 : Int) * 1099511627776 < ((360893281966 : Int)+1) * 344113380431002704896988282880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334821709312658866693347735502847 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F00AtanValue.lo))) = N3.frac (360893281966) 1099511627776 := root129_rdn_cert (360893281966 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86028345107750676224247070720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((360893281970 : Int)-1) * 86028345107750676224247070720000 < (28237129125324912162205515251919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9186794403183452807010550022143 rfl
  have hInt84 : (28237129125324912162205515251919 : Int) * 1099511627776 ≤ (360893281970 : Int) * 86028345107750676224247070720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76841550704567223417236520697856 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F00AtanValue.hi))) = N3.frac (360893281970) 1099511627776 := root129_rup_cert (360893281970 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082F00.g.lo = N3.frac (180446640983) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (360893281966 : Int) * 549755813888 = (180446640983 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F00AtanValue.lo))) = q11EdgeS001G010082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082F00.g.hi = N3.frac (180446640985) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (360893281970 : Int) * 549755813888 = (180446640985 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F00AtanValue.hi))) = q11EdgeS001G010082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082F00.l.lo = N3.frac (1172146545899) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172146545899 : Int) * 1099511627776 = (1172146545899 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.lo) = q11EdgeS001G010082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082F00.l.hi = N3.frac (293036636475) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (293036636475 : Int) * 274877906944 = (293036636475 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F00LogValue.hi) = q11EdgeS001G010082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082F00.a.lo = N3.frac (1693553216551) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1693553216551 : Int) * 1099511627776 = (1693553216551 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G010082F00AtanValue.lo = q11EdgeS001G010082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082F00.a.hi = N3.frac (1693553216553) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1693553216553 : Int) * 1099511627776 = (1693553216553 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G010082F00AtanValue.hi = q11EdgeS001G010082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082F00_exact : edge (q11EdgeS001G010082X + frequencyEdge 0) q11EdgeS001G010082Y = q11EdgeS001G010082F00 := by
  rw [q11EdgeS001G010082F00U_exact]
  exact q11EdgeS001G010082F00AtU_exact

end Li2Lean.P0.Q11Data
end
