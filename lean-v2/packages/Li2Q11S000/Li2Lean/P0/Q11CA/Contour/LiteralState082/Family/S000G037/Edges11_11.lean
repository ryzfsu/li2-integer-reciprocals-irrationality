/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082F02U : Rat := ((6135431212222234094381 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082F02LogArgument : Rat := ((37650298396704678493201495432249343215773161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082F02AtanArgument : Rat := ((6135431212222234094381 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082F02U_exact : q11EdgeS000G037082X + frequencyEdge 2 = q11EdgeS000G037082F02U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 2 + (5 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (6135431212222234094381 : Int) * 1251034646447456845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G037082X + frequencyEdge 2) = N3.frac (6135431212222234094381) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082F02U = N3.frac (6135431212222234094381) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6135431212222234094381 : Int) * 1251034646447456845000 = (6135431212222234094381 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X + frequencyEdge 2) = q11EdgeS000G037082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082F02LogArgument_exact : q11EdgeS000G037082F02U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082F02LogArgument := by
  have hBridge1 : q11EdgeS000G037082F02U = N3.frac (6135431212222234094381) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6135431212222234094381 : Int) * (6135431212222234094381 : Int) * (1565087686611913347569921368137354025000000 : Int) = (37643516159910792942120870432249343215773161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082F02U * q11EdgeS000G037082F02U) = N3.frac (37643516159910792942120870432249343215773161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02U ^ 2) = (q11EdgeS000G037082F02U * q11EdgeS000G037082F02U) := pow_two q11EdgeS000G037082F02U
  have hBridge8 : (q11EdgeS000G037082F02U ^ 2) = N3.frac (37643516159910792942120870432249343215773161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37643516159910792942120870432249343215773161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (37650298396704678493201495432249343215773161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082F02U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (37650298396704678493201495432249343215773161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082F02LogArgument = N3.frac (37650298396704678493201495432249343215773161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37650298396704678493201495432249343215773161 : Int) * 1565087686611913347569921368137354025000000 = (37650298396704678493201495432249343215773161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082F02U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082F02AtanArgument_exact : q11EdgeS000G037082F02U / q11EdgeS000G037082Y = q11EdgeS000G037082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G037082F02U = N3.frac (6135431212222234094381) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6135431212222234094381 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (6135431212222234094381 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082F02U / q11EdgeS000G037082Y) = N3.frac (6135431212222234094381) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082F02AtanArgument = N3.frac (6135431212222234094381) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6135431212222234094381 : Int) * 82354336825000000000 = (6135431212222234094381 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082F02U / q11EdgeS000G037082Y) = q11EdgeS000G037082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082F02LogK : Int := 5
def q11EdgeS000G037082F02LogDown : Rat := ((826569919023 : Rat) / 1099511627776)
def q11EdgeS000G037082F02LogUp : Rat := ((51660619939 : Rat) / 68719476736)
def q11EdgeS000G037082F02LogY : Rat := ((-272941708753 : Rat) / 1926081546799)
theorem q11EdgeS000G037082F02LogK_exact : logRed q11EdgeS000G037082F02LogArgument = q11EdgeS000G037082F02LogK := by
  have hBridge1 : q11EdgeS000G037082F02LogArgument = N3.frac (37650298396704678493201495432249343215773161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (686596020523198768173339454022308630876441 : Int) * 37650298396704678493201495432249343215773161 + (-16516994716538478715329004285462891007792995 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082F02LogArgument.num = (37650298396704678493201495432249343215773161 : Int) ∧ q11EdgeS000G037082F02LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (686596020523198768173339454022308630876441) (-16516994716538478715329004285462891007792995) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37650298396704678493201495432249343215773161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37650298396704678493201495432249343215773161 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37650298396704678493201495432249343215773161 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25041402985790613561118741890197664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37650298396704678493201495432249343215773161 : Int) * 1 * (25041402985790613561118741890197664400000000 : Int) = (37650298396704678493201495432249343215773161 : Int) * 1565087686611913347569921368137354025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082F02LogArgument / pow2z (4 : Int)) = N3.frac (37650298396704678493201495432249343215773161) (25041402985790613561118741890197664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (25041402985790613561118741890197664400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25041402985790613561118741890197664399999999 rfl
  have hInt41 : (4 : Int) * 25041402985790613561118741890197664400000000 < (37650298396704678493201495432249343215773161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12785283246951581235129518735957372047319482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G037082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G037082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37650298396704678493201495432249343215773161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G037082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G037082F02LogDown_exact : rdn (q11EdgeS000G037082F02LogArgument / pow2z q11EdgeS000G037082F02LogK) = q11EdgeS000G037082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F02LogArgument = N3.frac (37650298396704678493201495432249343215773161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50082805971581227122237483780395328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37650298396704678493201495432249343215773161 : Int) * 1 * (50082805971581227122237483780395328800000000 : Int) = (37650298396704678493201495432249343215773161 : Int) * 1565087686611913347569921368137354025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F02LogArgument / pow2z q11EdgeS000G037082F02LogK) = N3.frac (37650298396704678493201495432249343215773161) (50082805971581227122237483780395328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50082805971581227122237483780395328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826569919023 : Int) * 50082805971581227122237483780395328800000000 ≤ (37650298396704678493201495432249343215773161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38368302719906901333261243138190887082919936 rfl
  have hInt18 : (37650298396704678493201495432249343215773161 : Int) * 1099511627776 < ((826569919023 : Int)+1) * 50082805971581227122237483780395328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11714503251674325788976240642204441717080063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082F02LogArgument / pow2z q11EdgeS000G037082F02LogK)) = N3.frac (826569919023) 1099511627776 := root129_rdn_cert (826569919023 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F02LogDown = N3.frac (826569919023) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826569919023 : Int) * 1099511627776 = (826569919023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082F02LogArgument / pow2z q11EdgeS000G037082F02LogK)) = q11EdgeS000G037082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F02LogUp_exact : rup (q11EdgeS000G037082F02LogArgument / pow2z q11EdgeS000G037082F02LogK) = q11EdgeS000G037082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F02LogArgument = N3.frac (37650298396704678493201495432249343215773161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50082805971581227122237483780395328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37650298396704678493201495432249343215773161 : Int) * 1 * (50082805971581227122237483780395328800000000 : Int) = (37650298396704678493201495432249343215773161 : Int) * 1565087686611913347569921368137354025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F02LogArgument / pow2z q11EdgeS000G037082F02LogK) = N3.frac (37650298396704678493201495432249343215773161) (50082805971581227122237483780395328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50082805971581227122237483780395328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826569919024 : Int)-1) * 50082805971581227122237483780395328800000000 < (37650298396704678493201495432249343215773161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38368302719906901333261243138190887082919935 rfl
  have hInt18 : (37650298396704678493201495432249343215773161 : Int) * 1099511627776 ≤ (826569919024 : Int) * 50082805971581227122237483780395328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11714503251674325788976240642204441717080064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082F02LogArgument / pow2z q11EdgeS000G037082F02LogK)) = N3.frac (826569919024) 1099511627776 := root129_rup_cert (826569919024 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F02LogUp = N3.frac (51660619939) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826569919024 : Int) * 68719476736 = (51660619939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082F02LogArgument / pow2z q11EdgeS000G037082F02LogK)) = q11EdgeS000G037082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F02LogY_exact : logCoordinate q11EdgeS000G037082F02LogDown = q11EdgeS000G037082F02LogY := by
  have hBridge1 : q11EdgeS000G037082F02LogDown = N3.frac (826569919023) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826569919023 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272941708753 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082F02LogDown - (1 : Rat)) = N3.frac (-272941708753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826569919023 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926081546799 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082F02LogDown + (1 : Rat)) = N3.frac (1926081546799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272941708753 : Int) * 1099511627776 * (1926081546799 : Int) = (-272941708753 : Int) * 1099511627776 * (1926081546799 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082F02LogDown - (1 : Rat)) / (q11EdgeS000G037082F02LogDown + (1 : Rat))) = N3.frac (-272941708753) (1926081546799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082F02LogDown = ((q11EdgeS000G037082F02LogDown - (1 : Rat)) / (q11EdgeS000G037082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082F02LogDown = N3.frac (-272941708753) (1926081546799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt23 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272941708753 : Int) * 1926081546799 = (-272941708753 : Int) * 1926081546799 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082F02LogDown = q11EdgeS000G037082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082F02LogH0 : Rat := ((350174544722693551834824711714954112200621505700221497154068196862998284110376319294998975875390143261087454824325645313555124 : Rat) / 347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495)
def q11EdgeS000G037082F02LogH1 : Rat := ((31634288493826995380045651148350546520093840245755576806160489050318014748074979452093940194604522181 : Rat) / 93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495)
def q11EdgeS000G037082F02LogH2 : Rat := ((5128210641441891512469973321973983595395330436262680055489507385585050104224 : Rat) / 25272791906402082639434054549962836051534871568626285978068620107003538004495)
def q11EdgeS000G037082F02LogH3 : Rat := ((1384121778042173293549324549134203362922550580453295 : Rat) / 9537442140269176257247518993376925480590793866191093)
def q11EdgeS000G037082F02LogH4 : Rat := ((41478165961508979989945492 : Rat) / 367269222367043214287493699)
def q11EdgeS000G037082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F02LogP1 : Rat := ((74497176377007476815009 : Rat) / 3709790124919628427146401)
def q11EdgeS000G037082F02LogP2 : Rat := ((5549829288146960849341927403587548678807670081 : Rat) / 13762542770951192290400460307903211371703887252801)
def q11EdgeS000G037082F02LogP3 : Rat := ((413446611341365992936858295148867371596792451869090103844885941045729 : Rat) / 51056145265458752806937483939318860710171457714396537329431555771724319201)
def q11EdgeS000G037082F02LogP4 : Rat := ((30800605127573802195755965952839248543717122617807194058738106522522897947355736795742546561 : Rat) / 189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601)
def q11EdgeS000G037082F02LogP5 : Rat := ((2294558112707426418688446202602684788051772360333394442348318333858609000107779424835140278502688450936427166134049 : Rat) / 702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001)
def q11EdgeS000G037082F02LogP6 : Rat := ((170938100429658546897318739366841098001890256543697485770187021066618032752633359742410927802972951762276854750759342016901059394069141441 : Rat) / 2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401)
theorem q11EdgeS000G037082F02LogH6_exact : hsum (q11EdgeS000G037082F02LogY ^ 2) 6 0 = q11EdgeS000G037082F02LogH6 := by
  have hBridge1 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt2 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge6 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge8 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082F02LogH5_exact : hsum (q11EdgeS000G037082F02LogY ^ 2) 5 1 = q11EdgeS000G037082F02LogH5 := by
  have hBridge1 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt2 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge6 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge8 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74497176377007476815009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3709790124919628427146401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH6)) = q11EdgeS000G037082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 5 0 q11EdgeS000G037082F02LogH6 q11EdgeS000G037082F02LogH5 q11EdgeS000G037082F02LogH6_exact hBridge32
theorem q11EdgeS000G037082F02LogH4_exact : hsum (q11EdgeS000G037082F02LogY ^ 2) 4 2 = q11EdgeS000G037082F02LogH4 := by
  have hBridge1 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt2 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge6 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge8 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F02LogH4 = N3.frac (41478165961508979989945492) (367269222367043214287493699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40807691374115912698610411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74497176377007476815009 : Int) * (1 : Int) * (40807691374115912698610411 : Int) = (74497176377007476815009 : Int) * 3709790124919628427146401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH5) = N3.frac (74497176377007476815009) (40807691374115912698610411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40807691374115912698610411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367269222367043214287493699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40807691374115912698610411 + (74497176377007476815009 : Int) * 9) * (367269222367043214287493699 : Int) = (41478165961508979989945492 : Int) * 9 * 40807691374115912698610411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH5)) = N3.frac (41478165961508979989945492) (367269222367043214287493699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367269222367043214287493699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367269222367043214287493699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41478165961508979989945492 : Int) * 367269222367043214287493699 = (41478165961508979989945492 : Int) * 367269222367043214287493699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH5)) = q11EdgeS000G037082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 4 1 q11EdgeS000G037082F02LogH5 q11EdgeS000G037082F02LogH4 q11EdgeS000G037082F02LogH5_exact hBridge32
theorem q11EdgeS000G037082F02LogH3_exact : hsum (q11EdgeS000G037082F02LogY ^ 2) 3 3 = q11EdgeS000G037082F02LogH3 := by
  have hBridge1 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt2 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge6 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge8 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F02LogH3 = N3.frac (1384121778042173293549324549134203362922550580453295) (9537442140269176257247518993376925480590793866191093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F02LogH4 = N3.frac (41478165961508979989945492) (367269222367043214287493699) := rfl
  have hInt19 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367269222367043214287493699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1362491734324168036749645570482417925798684838027299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74497176377007476815009 : Int) * (41478165961508979989945492 : Int) * (1362491734324168036749645570482417925798684838027299 : Int) = (3090006245429322399954139807397919589123677489428 : Int) * 3709790124919628427146401 * 367269222367043214287493699 := rfl
  have hBridge23 : ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH4) = N3.frac (3090006245429322399954139807397919589123677489428) (1362491734324168036749645570482417925798684838027299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1362491734324168036749645570482417925798684838027299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9537442140269176257247518993376925480590793866191093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1362491734324168036749645570482417925798684838027299 + (3090006245429322399954139807397919589123677489428 : Int) * 7) * (9537442140269176257247518993376925480590793866191093 : Int) = (1384121778042173293549324549134203362922550580453295 : Int) * 7 * 1362491734324168036749645570482417925798684838027299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH4)) = N3.frac (1384121778042173293549324549134203362922550580453295) (9537442140269176257247518993376925480590793866191093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9537442140269176257247518993376925480590793866191093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9537442140269176257247518993376925480590793866191093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1384121778042173293549324549134203362922550580453295 : Int) * 9537442140269176257247518993376925480590793866191093 = (1384121778042173293549324549134203362922550580453295 : Int) * 9537442140269176257247518993376925480590793866191093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH4)) = q11EdgeS000G037082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 3 2 q11EdgeS000G037082F02LogH4 q11EdgeS000G037082F02LogH3 q11EdgeS000G037082F02LogH4_exact hBridge32
theorem q11EdgeS000G037082F02LogH2_exact : hsum (q11EdgeS000G037082F02LogY ^ 2) 2 4 = q11EdgeS000G037082F02LogH2 := by
  have hBridge1 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt2 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge6 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge8 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F02LogH2 = N3.frac (5128210641441891512469973321973983595395330436262680055489507385585050104224) (25272791906402082639434054549962836051534871568626285978068620107003538004495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F02LogH3 = N3.frac (1384121778042173293549324549134203362922550580453295) (9537442140269176257247518993376925480590793866191093) := rfl
  have hInt19 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9537442140269176257247518993376925480590793866191093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5054558381280416527886810909992567210306974313725257195613724021400707600899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74497176377007476815009 : Int) * (1384121778042173293549324549134203362922550580453295 : Int) * (5054558381280416527886810909992567210306974313725257195613724021400707600899 : Int) = (14730452032294996916632482396283277017671224507484571975156672836868500665 : Int) * 3709790124919628427146401 * 9537442140269176257247518993376925480590793866191093 := rfl
  have hBridge23 : ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH3) = N3.frac (14730452032294996916632482396283277017671224507484571975156672836868500665) (5054558381280416527886810909992567210306974313725257195613724021400707600899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5054558381280416527886810909992567210306974313725257195613724021400707600899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25272791906402082639434054549962836051534871568626285978068620107003538004495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5054558381280416527886810909992567210306974313725257195613724021400707600899 + (14730452032294996916632482396283277017671224507484571975156672836868500665 : Int) * 5) * (25272791906402082639434054549962836051534871568626285978068620107003538004495 : Int) = (5128210641441891512469973321973983595395330436262680055489507385585050104224 : Int) * 5 * 5054558381280416527886810909992567210306974313725257195613724021400707600899 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH3)) = N3.frac (5128210641441891512469973321973983595395330436262680055489507385585050104224) (25272791906402082639434054549962836051534871568626285978068620107003538004495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25272791906402082639434054549962836051534871568626285978068620107003538004495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25272791906402082639434054549962836051534871568626285978068620107003538004495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5128210641441891512469973321973983595395330436262680055489507385585050104224 : Int) * 25272791906402082639434054549962836051534871568626285978068620107003538004495 = (5128210641441891512469973321973983595395330436262680055489507385585050104224 : Int) * 25272791906402082639434054549962836051534871568626285978068620107003538004495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH3)) = q11EdgeS000G037082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 2 3 q11EdgeS000G037082F02LogH3 q11EdgeS000G037082F02LogH2 q11EdgeS000G037082F02LogH3_exact hBridge32
theorem q11EdgeS000G037082F02LogH1_exact : hsum (q11EdgeS000G037082F02LogY ^ 2) 1 5 = q11EdgeS000G037082F02LogH1 := by
  have hBridge1 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt2 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge6 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge8 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F02LogH1 = N3.frac (31634288493826995380045651148350546520093840245755576806160489050318014748074979452093940194604522181) (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F02LogH2 = N3.frac (5128210641441891512469973321973983595395330436262680055489507385585050104224) (25272791906402082639434054549962836051534871568626285978068620107003538004495) := rfl
  have hInt19 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25272791906402082639434054549962836051534871568626285978068620107003538004495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74497176377007476815009 : Int) * (5128210641441891512469973321973983595395330436262680055489507385585050104224 : Int) * (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 : Int) = (382037212653943240283268143735442250918666101222510804386416342100879073850420119369313279017498016 : Int) * 3709790124919628427146401 * 25272791906402082639434054549962836051534871568626285978068620107003538004495 := rfl
  have hBridge23 : ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH2) = N3.frac (382037212653943240283268143735442250918666101222510804386416342100879073850420119369313279017498016) (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 + (382037212653943240283268143735442250918666101222510804386416342100879073850420119369313279017498016 : Int) * 3) * (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 : Int) = (31634288493826995380045651148350546520093840245755576806160489050318014748074979452093940194604522181 : Int) * 3 * 93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH2)) = N3.frac (31634288493826995380045651148350546520093840245755576806160489050318014748074979452093940194604522181) (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31634288493826995380045651148350546520093840245755576806160489050318014748074979452093940194604522181 : Int) * 93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 = (31634288493826995380045651148350546520093840245755576806160489050318014748074979452093940194604522181 : Int) * 93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH2)) = q11EdgeS000G037082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 1 4 q11EdgeS000G037082F02LogH2 q11EdgeS000G037082F02LogH1 q11EdgeS000G037082F02LogH2_exact hBridge32
theorem q11EdgeS000G037082F02LogH0_exact : hsum (q11EdgeS000G037082F02LogY ^ 2) 0 6 = q11EdgeS000G037082F02LogH0 := by
  have hBridge1 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt2 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge6 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge8 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F02LogH0 = N3.frac (350174544722693551834824711714954112200621505700221497154068196862998284110376319294998975875390143261087454824325645313555124) (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F02LogH1 = N3.frac (31634288493826995380045651148350546520093840245755576806160489050318014748074979452093940194604522181) (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495) := rfl
  have hInt19 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74497176377007476815009 : Int) * (31634288493826995380045651148350546520093840245755576806160489050318014748074979452093940194604522181 : Int) * (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 : Int) = (2356665169485767874274234701593390155715385556831129021304746206495328125656023163352184575010567575248290685709262174214629 : Int) * 3709790124919628427146401 * 93756753843519156419287149013845312807525522433599198005322218124651407022673677998173880746761072495 := rfl
  have hBridge23 : ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH1) = N3.frac (2356665169485767874274234701593390155715385556831129021304746206495328125656023163352184575010567575248290685709262174214629) (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 + (2356665169485767874274234701593390155715385556831129021304746206495328125656023163352184575010567575248290685709262174214629 : Int) * 1) * (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 : Int) = (350174544722693551834824711714954112200621505700221497154068196862998284110376319294998975875390143261087454824325645313555124 : Int) * 1 * 347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH1)) = N3.frac (350174544722693551834824711714954112200621505700221497154068196862998284110376319294998975875390143261087454824325645313555124) (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350174544722693551834824711714954112200621505700221497154068196862998284110376319294998975875390143261087454824325645313555124 : Int) * 347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 = (350174544722693551834824711714954112200621505700221497154068196862998284110376319294998975875390143261087454824325645313555124 : Int) * 347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F02LogY ^ 2) * q11EdgeS000G037082F02LogH1)) = q11EdgeS000G037082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 0 5 q11EdgeS000G037082F02LogH1 q11EdgeS000G037082F02LogH0 q11EdgeS000G037082F02LogH1_exact hBridge32
theorem q11EdgeS000G037082F02LogP0_exact : (q11EdgeS000G037082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F02LogP0 := by
  have hBridge1 : q11EdgeS000G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082F02LogP1_exact : (q11EdgeS000G037082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F02LogP1 := by
  have hBridge1 : q11EdgeS000G037082F02LogP1 = N3.frac (74497176377007476815009) (3709790124919628427146401) := rfl
  have hBridge2 : q11EdgeS000G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt4 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge8 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge10 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74497176377007476815009 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1 * 3709790124919628427146401 := rfl
  have hBridge15 : (q11EdgeS000G037082F02LogP0 * (q11EdgeS000G037082F02LogY ^ 2)) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74497176377007476815009 : Int) * 3709790124919628427146401 = (74497176377007476815009 : Int) * 3709790124919628427146401 := rfl
  have hBridge19 : (q11EdgeS000G037082F02LogP0 * (q11EdgeS000G037082F02LogY ^ 2)) = q11EdgeS000G037082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 0 q11EdgeS000G037082F02LogP0 q11EdgeS000G037082F02LogP1 q11EdgeS000G037082F02LogP0_exact hBridge19
theorem q11EdgeS000G037082F02LogP2_exact : (q11EdgeS000G037082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F02LogP2 := by
  have hBridge1 : q11EdgeS000G037082F02LogP2 = N3.frac (5549829288146960849341927403587548678807670081) (13762542770951192290400460307903211371703887252801) := rfl
  have hBridge2 : q11EdgeS000G037082F02LogP1 = N3.frac (74497176377007476815009) (3709790124919628427146401) := rfl
  have hBridge3 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt4 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge8 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge10 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge9.trans hBridge8
  have hInt11 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13762542770951192290400460307903211371703887252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74497176377007476815009 : Int) * (74497176377007476815009 : Int) * (13762542770951192290400460307903211371703887252801 : Int) = (5549829288146960849341927403587548678807670081 : Int) * 3709790124919628427146401 * 3709790124919628427146401 := rfl
  have hBridge15 : (q11EdgeS000G037082F02LogP1 * (q11EdgeS000G037082F02LogY ^ 2)) = N3.frac (5549829288146960849341927403587548678807670081) (13762542770951192290400460307903211371703887252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13762542770951192290400460307903211371703887252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13762542770951192290400460307903211371703887252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5549829288146960849341927403587548678807670081 : Int) * 13762542770951192290400460307903211371703887252801 = (5549829288146960849341927403587548678807670081 : Int) * 13762542770951192290400460307903211371703887252801 := rfl
  have hBridge19 : (q11EdgeS000G037082F02LogP1 * (q11EdgeS000G037082F02LogY ^ 2)) = q11EdgeS000G037082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 1 q11EdgeS000G037082F02LogP1 q11EdgeS000G037082F02LogP2 q11EdgeS000G037082F02LogP1_exact hBridge19
theorem q11EdgeS000G037082F02LogP3_exact : (q11EdgeS000G037082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F02LogP3 := by
  have hBridge1 : q11EdgeS000G037082F02LogP3 = N3.frac (413446611341365992936858295148867371596792451869090103844885941045729) (51056145265458752806937483939318860710171457714396537329431555771724319201) := rfl
  have hBridge2 : q11EdgeS000G037082F02LogP2 = N3.frac (5549829288146960849341927403587548678807670081) (13762542770951192290400460307903211371703887252801) := rfl
  have hBridge3 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt4 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge8 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge10 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge9.trans hBridge8
  have hInt11 : (13762542770951192290400460307903211371703887252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51056145265458752806937483939318860710171457714396537329431555771724319201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5549829288146960849341927403587548678807670081 : Int) * (74497176377007476815009 : Int) * (51056145265458752806937483939318860710171457714396537329431555771724319201 : Int) = (413446611341365992936858295148867371596792451869090103844885941045729 : Int) * 13762542770951192290400460307903211371703887252801 * 3709790124919628427146401 := rfl
  have hBridge15 : (q11EdgeS000G037082F02LogP2 * (q11EdgeS000G037082F02LogY ^ 2)) = N3.frac (413446611341365992936858295148867371596792451869090103844885941045729) (51056145265458752806937483939318860710171457714396537329431555771724319201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51056145265458752806937483939318860710171457714396537329431555771724319201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51056145265458752806937483939318860710171457714396537329431555771724319201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413446611341365992936858295148867371596792451869090103844885941045729 : Int) * 51056145265458752806937483939318860710171457714396537329431555771724319201 = (413446611341365992936858295148867371596792451869090103844885941045729 : Int) * 51056145265458752806937483939318860710171457714396537329431555771724319201 := rfl
  have hBridge19 : (q11EdgeS000G037082F02LogP2 * (q11EdgeS000G037082F02LogY ^ 2)) = q11EdgeS000G037082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 2 q11EdgeS000G037082F02LogP2 q11EdgeS000G037082F02LogP3 q11EdgeS000G037082F02LogP2_exact hBridge19
theorem q11EdgeS000G037082F02LogP4_exact : (q11EdgeS000G037082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F02LogP4 := by
  have hBridge1 : q11EdgeS000G037082F02LogP4 = N3.frac (30800605127573802195755965952839248543717122617807194058738106522522897947355736795742546561) (189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601) := rfl
  have hBridge2 : q11EdgeS000G037082F02LogP3 = N3.frac (413446611341365992936858295148867371596792451869090103844885941045729) (51056145265458752806937483939318860710171457714396537329431555771724319201) := rfl
  have hBridge3 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt4 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge8 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge10 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge9.trans hBridge8
  have hInt11 : (51056145265458752806937483939318860710171457714396537329431555771724319201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413446611341365992936858295148867371596792451869090103844885941045729 : Int) * (74497176377007476815009 : Int) * (189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601 : Int) = (30800605127573802195755965952839248543717122617807194058738106522522897947355736795742546561 : Int) * 51056145265458752806937483939318860710171457714396537329431555771724319201 * 3709790124919628427146401 := rfl
  have hBridge15 : (q11EdgeS000G037082F02LogP3 * (q11EdgeS000G037082F02LogY ^ 2)) = N3.frac (30800605127573802195755965952839248543717122617807194058738106522522897947355736795742546561) (189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30800605127573802195755965952839248543717122617807194058738106522522897947355736795742546561 : Int) * 189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601 = (30800605127573802195755965952839248543717122617807194058738106522522897947355736795742546561 : Int) * 189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601 := rfl
  have hBridge19 : (q11EdgeS000G037082F02LogP3 * (q11EdgeS000G037082F02LogY ^ 2)) = q11EdgeS000G037082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 3 q11EdgeS000G037082F02LogP3 q11EdgeS000G037082F02LogP4 q11EdgeS000G037082F02LogP3_exact hBridge19
theorem q11EdgeS000G037082F02LogP5_exact : (q11EdgeS000G037082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F02LogP5 := by
  have hBridge1 : q11EdgeS000G037082F02LogP5 = N3.frac (2294558112707426418688446202602684788051772360333394442348318333858609000107779424835140278502688450936427166134049) (702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001) := rfl
  have hBridge2 : q11EdgeS000G037082F02LogP4 = N3.frac (30800605127573802195755965952839248543717122617807194058738106522522897947355736795742546561) (189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601) := rfl
  have hBridge3 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt4 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge8 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge10 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge9.trans hBridge8
  have hInt11 : (189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30800605127573802195755965952839248543717122617807194058738106522522897947355736795742546561 : Int) * (74497176377007476815009 : Int) * (702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001 : Int) = (2294558112707426418688446202602684788051772360333394442348318333858609000107779424835140278502688450936427166134049 : Int) * 189407583522260922059165957603727904661667722088079187889539834595255367722573086864997738882345601 * 3709790124919628427146401 := rfl
  have hBridge15 : (q11EdgeS000G037082F02LogP4 * (q11EdgeS000G037082F02LogY ^ 2)) = N3.frac (2294558112707426418688446202602684788051772360333394442348318333858609000107779424835140278502688450936427166134049) (702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2294558112707426418688446202602684788051772360333394442348318333858609000107779424835140278502688450936427166134049 : Int) * 702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001 = (2294558112707426418688446202602684788051772360333394442348318333858609000107779424835140278502688450936427166134049 : Int) * 702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001 := rfl
  have hBridge19 : (q11EdgeS000G037082F02LogP4 * (q11EdgeS000G037082F02LogY ^ 2)) = q11EdgeS000G037082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 4 q11EdgeS000G037082F02LogP4 q11EdgeS000G037082F02LogP5 q11EdgeS000G037082F02LogP4_exact hBridge19
theorem q11EdgeS000G037082F02LogP6_exact : (q11EdgeS000G037082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F02LogP6 := by
  have hBridge1 : q11EdgeS000G037082F02LogP6 = N3.frac (170938100429658546897318739366841098001890256543697485770187021066618032752633359742410927802972951762276854750759342016901059394069141441) (2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401) := rfl
  have hBridge2 : q11EdgeS000G037082F02LogP5 = N3.frac (2294558112707426418688446202602684788051772360333394442348318333858609000107779424835140278502688450936427166134049) (702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001) := rfl
  have hBridge3 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hInt4 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge8 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge10 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge9.trans hBridge8
  have hInt11 : (702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2294558112707426418688446202602684788051772360333394442348318333858609000107779424835140278502688450936427166134049 : Int) * (74497176377007476815009 : Int) * (2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401 : Int) = (170938100429658546897318739366841098001890256543697485770187021066618032752633359742410927802972951762276854750759342016901059394069141441 : Int) * 702662382935773300930405004067395398070517414431091652793461516477783749464081406326559174344201163001695281088113905332001 * 3709790124919628427146401 := rfl
  have hBridge15 : (q11EdgeS000G037082F02LogP5 * (q11EdgeS000G037082F02LogY ^ 2)) = N3.frac (170938100429658546897318739366841098001890256543697485770187021066618032752633359742410927802972951762276854750759342016901059394069141441) (2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170938100429658546897318739366841098001890256543697485770187021066618032752633359742410927802972951762276854750759342016901059394069141441 : Int) * 2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401 = (170938100429658546897318739366841098001890256543697485770187021066618032752633359742410927802972951762276854750759342016901059394069141441 : Int) * 2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401 := rfl
  have hBridge19 : (q11EdgeS000G037082F02LogP5 * (q11EdgeS000G037082F02LogY ^ 2)) = q11EdgeS000G037082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02LogY ^ 2) 5 q11EdgeS000G037082F02LogP5 q11EdgeS000G037082F02LogP6 q11EdgeS000G037082F02LogP5_exact hBridge19
def q11EdgeS000G037082F02LogPositive : QI := ⟨((3496885711739 : Rat) / 1099511627776), ((3496885711783 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F02LogPositive_exact : logPos q11EdgeS000G037082F02LogArgument q11EdgeS000G037082F02LogK = q11EdgeS000G037082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082F02LogArgument q11EdgeS000G037082F02LogK q11EdgeS000G037082F02LogDown q11EdgeS000G037082F02LogUp q11EdgeS000G037082F02LogY q11EdgeS000G037082F02LogH0 q11EdgeS000G037082F02LogP6 q11EdgeS000G037082F02LogPositive
    q11EdgeS000G037082F02LogDown_exact q11EdgeS000G037082F02LogUp_exact q11EdgeS000G037082F02LogY_exact q11EdgeS000G037082F02LogH0_exact q11EdgeS000G037082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F02LogDown = N3.frac (826569919023) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082F02LogUp = N3.frac (51660619939) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G037082F02LogY = N3.frac (-272941708753) (1926081546799) := rfl
  have hBridge7 : q11EdgeS000G037082F02LogH0 = N3.frac (350174544722693551834824711714954112200621505700221497154068196862998284110376319294998975875390143261087454824325645313555124) (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495) := rfl
  have hBridge8 : q11EdgeS000G037082F02LogP6 = N3.frac (170938100429658546897318739366841098001890256543697485770187021066618032752633359742410927802972951762276854750759342016901059394069141441) (2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826569919023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826569919022 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926081546799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926081546798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272941708753 : Int) * 1 < (0 : Int) * 1926081546799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272941708752 rfl
  have hBridge16 : q11EdgeS000G037082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082F02LogY) = N3.frac (272941708753) (1926081546799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272941708753) (1926081546799))
  have hInt18 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272941708753 : Int) * (350174544722693551834824711714954112200621505700221497154068196862998284110376319294998975875390143261087454824325645313555124 : Int) * (669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 : Int) = (-95577238598415796574571835227710192447021718914418185203815300157280345903993081046243744762814009702214677732723135062801142017818800372 : Int) * 1926081546799 * 347817879553207783960550477013360722044906120143390368132763450656502955984720296131646791300379575685839164138616383139340495 := rfl
  have hBridge22 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0) = N3.frac (-95577238598415796574571835227710192447021718914418185203815300157280345903993081046243744762814009702214677732723135062801142017818800372) (669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-95577238598415796574571835227710192447021718914418185203815300157280345903993081046243744762814009702214677732723135062801142017818800372 : Int) * (669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 : Int) = (-191154477196831593149143670455420384894043437828836370407630600314560691807986162092487489525628019404429355465446270125602284035637600744 : Int) * 1 * 669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) = N3.frac (-191154477196831593149143670455420384894043437828836370407630600314560691807986162092487489525628019404429355465446270125602284035637600744) (669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5020774491486907397940286467082209041529047902001517684292005674236042854425924370268785810048586123084678698867781848718325305465583303268671275988933373388399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272941708753 : Int) * (170938100429658546897318739366841098001890256543697485770187021066618032752633359742410927802972951762276854750759342016901059394069141441 : Int) * (5020774491486907397940286467082209041529047902001517684292005674236042854425924370268785810048586123084678698867781848718325305465583303268671275988933373388399 : Int) = (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073 : Int) * 1926081546799 * 2606729969367626220128663813696809415557993814541578410654314282144752838513653903361979639289044094965194410824073963932724480961999956246937278401 := rfl
  have hBridge32 : ((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) = N3.frac (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073) (5020774491486907397940286467082209041529047902001517684292005674236042854425924370268785810048586123084678698867781848718325305465583303268671275988933373388399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926081546799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272941708753 : Int) * (-272941708753 : Int) * (3709790124919628427146401 : Int) = (74497176377007476815009 : Int) * 1926081546799 * 1926081546799 := rfl
  have hBridge37 : (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) = N3.frac (74497176377007476815009) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082F02LogY ^ 2) = (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogY) := pow_two q11EdgeS000G037082F02LogY
  have hBridge39 : (q11EdgeS000G037082F02LogY ^ 2) = N3.frac (74497176377007476815009) (3709790124919628427146401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3709790124919628427146401 - (74497176377007476815009 : Int) * 1) * (3709790124919628427146401 : Int) = (3635292948542620950331392 : Int) * 1 * 3709790124919628427146401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2)) = N3.frac (3635292948542620950331392) (3709790124919628427146401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5020774491486907397940286467082209041529047902001517684292005674236042854425924370268785810048586123084678698867781848718325305465583303268671275988933373388399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3709790124919628427146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4919951126755571417790587849077454613764704050708067872275954158165903442343982837531233575566271733182980208216868857433368731497160241967252285169479563870208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3635292948542620950331392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073 : Int) * 3709790124919628427146401 * (4919951126755571417790587849077454613764704050708067872275954158165903442343982837531233575566271733182980208216868857433368731497160241967252285169479563870208 : Int) = (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073 : Int) * 5020774491486907397940286467082209041529047902001517684292005674236042854425924370268785810048586123084678698867781848718325305465583303268671275988933373388399 * (3635292948542620950331392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))) = N3.frac (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073) (4919951126755571417790587849077454613764704050708067872275954158165903442343982837531233575566271733182980208216868857433368731497160241967252285169479563870208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4919951126755571417790587849077454613764704050708067872275954158165903442343982837531233575566271733182980208216868857433368731497160241967252285169479563870208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2459975563377785708895293924538727306882352025354033936137977079082951721171991418765616787783135866591490104108434428716684365748580120983626142584739781935104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073 : Int) * (2459975563377785708895293924538727306882352025354033936137977079082951721171991418765616787783135866591490104108434428716684365748580120983626142584739781935104 : Int) = (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073 : Int) * 1 * 4919951126755571417790587849077454613764704050708067872275954158165903442343982837531233575566271733182980208216868857433368731497160241967252285169479563870208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2)))) = N3.frac (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073) (2459975563377785708895293924538727306882352025354033936137977079082951721171991418765616787783135866591490104108434428716684365748580120983626142584739781935104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G037082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G037082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G037082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((51660619939 : Int) * 1099511627776 - (826569919023 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G037082F02LogUp - q11EdgeS000G037082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826569919023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826569919023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826569919023 : Int) = (1 : Int) * 1099511627776 * (826569919023 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082F02LogUp - q11EdgeS000G037082F02LogDown) / q11EdgeS000G037082F02LogDown) = N3.frac (1) (826569919023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2459975563377785708895293924538727306882352025354033936137977079082951721171991418765616787783135866591490104108434428716684365748580120983626142584739781935104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-191154477196831593149143670455420384894043437828836370407630600314560691807986162092487489525628019404429355465446270125602284035637600744 : Int) * 2459975563377785708895293924538727306882352025354033936137977079082951721171991418765616787783135866591490104108434428716684365748580120983626142584739781935104 - (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073 : Int) * 669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505) * (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 : Int) = (-115817087180363783074228759335836705095325786982579582365683254438279951836303114269759776461128342073775542214035103607540858661731611169089916118452474245249653 : Int) * 669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 * 2459975563377785708895293924538727306882352025354033936137977079082951721171991418765616787783135866591490104108434428716684365748580120983626142584739781935104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))))) = N3.frac (-115817087180363783074228759335836705095325786982579582365683254438279951836303114269759776461128342073775542214035103607540858661731611169089916118452474245249653) (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-115817087180363783074228759335836705095325786982579582365683254438279951836303114269759776461128342073775542214035103607540858661731611169089916118452474245249653 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160) * (7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 : Int) = (24622176013393750586545362952214481933550022705778069744809165932954759491331179867251220901668770591943841189658007187132563580196683570506314221088796223501698633279051894047 : Int) * 405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))))) + ((q11EdgeS000G037082F02LogK : Rat) * L2.lo)) = N3.frac (24622176013393750586545362952214481933550022705778069744809165932954759491331179867251220901668770591943841189658007187132563580196683570506314221088796223501698633279051894047) (7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2459975563377785708895293924538727306882352025354033936137977079082951721171991418765616787783135866591490104108434428716684365748580120983626142584739781935104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-191154477196831593149143670455420384894043437828836370407630600314560691807986162092487489525628019404429355465446270125602284035637600744 : Int) * 2459975563377785708895293924538727306882352025354033936137977079082951721171991418765616787783135866591490104108434428716684365748580120983626142584739781935104 + (46656137222262927270485163156873458596462660645018331578824747794305534506267069368604998558443553567436087381534640734370924556753174258734184733073 : Int) * 669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505) * (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 : Int) = (-115817087164967257790881993336576601253557545645746904352827205017267785064182287882691643569488692549489169536781194771634427219389206065361368613070193283335563 : Int) * 669925599454190723552984085161411113305604278224523051929231064430849925491165882182611587922960229772808388544439493684703764158338325505 * 2459975563377785708895293924538727306882352025354033936137977079082951721171991418765616787783135866591490104108434428716684365748580120983626142584739781935104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))))) = N3.frac (-115817087164967257790881993336576601253557545645746904352827205017267785064182287882691643569488692549489169536781194771634427219389206065361368613070193283335563) (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826569919023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-115817087164967257790881993336576601253557545645746904352827205017267785064182287882691643569488692549489169536781194771634427219389206065361368613070193283335563 : Int) * 826569919023 + (1 : Int) * 405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160) * (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 : Int) = (-115817087164476197133318866790177600751118848751819050131431235062582488914310028591646336825870933681009213440033187085000131126712666126799975960483974158517643 : Int) * 405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 * 826569919023 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))))) + ((q11EdgeS000G037082F02LogUp - q11EdgeS000G037082F02LogDown) / q11EdgeS000G037082F02LogDown)) = N3.frac (-115817087164476197133318866790177600751118848751819050131431235062582488914310028591646336825870933681009213440033187085000131126712666126799975960483974158517643) (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-115817087164476197133318866790177600751118848751819050131431235062582488914310028591646336825870933681009213440033187085000131126712666126799975960483974158517643 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160) * (7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 : Int) = (24622176013696782239814928007784050139460620616058392435056319401975880343216153713083223060887068575366081687703413597587861181341634502932408367048861658654582192842353177313 : Int) * 405895967957334641967723497548890005635588084183415599462766218048687033993378584096326769984217417987595867177891680738252920348515719962298313526482064019292160 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))))) + ((q11EdgeS000G037082F02LogUp - q11EdgeS000G037082F02LogDown) / q11EdgeS000G037082F02LogDown)) + ((q11EdgeS000G037082F02LogK : Rat) * L2.hi)) = N3.frac (24622176013696782239814928007784050139460620616058392435056319401975880343216153713083223060887068575366081687703413597587861181341634502932408367048861658654582192842353177313) (7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496885711739 : Int) * 7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 ≤ (24622176013393750586545362952214481933550022705778069744809165932954759491331179867251220901668770591943841189658007187132563580196683570506314221088796223501698633279051894047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6723763899254432678401422171180653963329068362452777427038181106283423946522332101915919543313745383620923159826640345910998381128097933855976356721297812844832465592854249472 rfl
  have hInt115 : (24622176013393750586545362952214481933550022705778069744809165932954759491331179867251220901668770591943841189658007187132563580196683570506314221088796223501698633279051894047 : Int) * 1099511627776 < ((3496885711739 : Int)+1) * 7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1018087296220852698485393806848406507930775162163761564179741448661320811957331443622539662012667160392975063628630053912246101837671260981561666778802590355167534407145750527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))))) + ((q11EdgeS000G037082F02LogK : Rat) * L2.lo))) = N3.frac (3496885711739) 1099511627776 := root129_rdn_cert (3496885711739 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496885711783 : Int)-1) * 7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 < (24622176013696782239814928007784050139460620616058392435056319401975880343216153713083223060887068575366081687703413597587861181341634502932408367048861658654582192842353177313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7010988847889068241092168006148506360897402420136751278565288423722790477828366759019713191083919117877048270419463870904486649063777798217922242637754470879278141702183845887 rfl
  have hInt119 : (24622176013696782239814928007784050139460620616058392435056319401975880343216153713083223060887068575366081687703413597587861181341634502932408367048861658654582192842353177313 : Int) * 1099511627776 ≤ (3496885711783 : Int) * 7741851195475285376886815978029060471259843524616538991217922554944744758479663545538459205326412544013898223455270399823244482965769194837538023500100403200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730862347586217135794647971880554110362441104479787712652634131221954280651296786518746014242493426136849953035806528918757833901991396619615780862345932320721858297816154112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))))) + ((q11EdgeS000G037082F02LogUp - q11EdgeS000G037082F02LogDown) / q11EdgeS000G037082F02LogDown)) + ((q11EdgeS000G037082F02LogK : Rat) * L2.hi))) = N3.frac (3496885711783) 1099511627776 := root129_rup_cert (3496885711783 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082F02LogPositive.lo = N3.frac (3496885711739) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G037082F02LogPositive.hi = N3.frac (3496885711783) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496885711739 : Int) * 1099511627776 = (3496885711739 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))))) + ((q11EdgeS000G037082F02LogK : Rat) * L2.lo))) = q11EdgeS000G037082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496885711783 : Int) * 1099511627776 = (3496885711783 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082F02LogY * q11EdgeS000G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F02LogY) * q11EdgeS000G037082F02LogP6) / ((1 : Rat) - (q11EdgeS000G037082F02LogY ^ 2))))) + ((q11EdgeS000G037082F02LogUp - q11EdgeS000G037082F02LogDown) / q11EdgeS000G037082F02LogDown)) + ((q11EdgeS000G037082F02LogK : Rat) * L2.hi))) = q11EdgeS000G037082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082F02LogValue : QI := ⟨((3496885711739 : Rat) / 1099511627776), ((3496885711783 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F02LogValue_exact : logI q11EdgeS000G037082F02LogArgument = q11EdgeS000G037082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082F02LogArgument q11EdgeS000G037082F02LogK q11EdgeS000G037082F02LogPositive q11EdgeS000G037082F02LogValue q11EdgeS000G037082F02LogK_exact q11EdgeS000G037082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F02LogArgument = N3.frac (37650298396704678493201495432249343215773161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (37650298396704678493201495432249343215773161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37650298396704678493201495432249343215773160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F02LogPositive.lo = N3.frac (3496885711739) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082F02LogPositive.hi = N3.frac (3496885711783) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082F02LogValue.lo = N3.frac (3496885711739) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082F02LogValue.hi = N3.frac (3496885711783) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496885711739 : Int) * 1099511627776 = (3496885711739 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082F02LogPositive.lo = q11EdgeS000G037082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496885711783 : Int) * 1099511627776 = (3496885711783 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082F02LogPositive.hi = q11EdgeS000G037082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082F02AtanMagnitude : Rat := ((6135431212222234094381 : Rat) / 82354336825000000000)
def q11EdgeS000G037082F02AtanReduced : Rat := ((82354336825000000000 : Rat) / 6135431212222234094381)
def q11EdgeS000G037082F02AtanRatio : Rat := ((82354336825000000000 : Rat) / 6135431212222234094381)
def q11EdgeS000G037082F02AtanDown : Rat := ((14758465673 : Rat) / 1099511627776)
def q11EdgeS000G037082F02AtanUp : Rat := ((7379232837 : Rat) / 549755813888)
def q11EdgeS000G037082F02AtanIndex : Nat := 0
theorem q11EdgeS000G037082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082F02AtanArgument = q11EdgeS000G037082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082F02AtanArgument = N3.frac (6135431212222234094381) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (6135431212222234094381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6135431212222234094381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082F02AtanMagnitude = N3.frac (6135431212222234094381) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6135431212222234094381 : Int) * 82354336825000000000 = (6135431212222234094381 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082F02AtanArgument = q11EdgeS000G037082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082F02AtanMagnitude = q11EdgeS000G037082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G037082F02AtanMagnitude = N3.frac (6135431212222234094381) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (6135431212222234094381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6053076875397234094380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (6135431212222234094381 : Int) = (82354336825000000000 : Int) * 1 * (6135431212222234094381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082F02AtanMagnitude) = N3.frac (82354336825000000000) (6135431212222234094381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082F02AtanReduced = N3.frac (82354336825000000000) (6135431212222234094381) := rfl
  have hInt14 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 6135431212222234094381 = (82354336825000000000 : Int) * 6135431212222234094381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082F02AtanMagnitude) = q11EdgeS000G037082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082F02AtanIndex_exact : atIdx q11EdgeS000G037082F02AtanReduced = q11EdgeS000G037082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G037082F02AtanReduced = N3.frac (82354336825000000000) (6135431212222234094381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6135431212222234094381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6135431212222234094380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 6135431212222234094381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5476596517622234094380 rfl
  have hBridge13 : q11EdgeS000G037082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082F02AtanIndex]
theorem q11EdgeS000G037082F02AtanRatio_exact : (q11EdgeS000G037082F02AtanReduced - (q11EdgeS000G037082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082F02AtanReduced * ((q11EdgeS000G037082F02AtanIndex : Rat) / 4)) = q11EdgeS000G037082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G037082F02AtanReduced = N3.frac (82354336825000000000) (6135431212222234094381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 6135431212222234094381) * (6135431212222234094381 : Int) = (82354336825000000000 : Int) * 6135431212222234094381 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082F02AtanReduced - ((q11EdgeS000G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (6135431212222234094381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6135431212222234094381 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082F02AtanReduced * ((q11EdgeS000G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082F02AtanReduced * ((q11EdgeS000G037082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (6135431212222234094381 : Int) = (82354336825000000000 : Int) * 6135431212222234094381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F02AtanReduced - ((q11EdgeS000G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F02AtanReduced * ((q11EdgeS000G037082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (6135431212222234094381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082F02AtanRatio = N3.frac (82354336825000000000) (6135431212222234094381) := rfl
  have hInt35 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6135431212222234094381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 6135431212222234094381 = (82354336825000000000 : Int) * 6135431212222234094381 := rfl
  have hBridge38 : ((q11EdgeS000G037082F02AtanReduced - ((q11EdgeS000G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F02AtanReduced * ((q11EdgeS000G037082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082F02AtanDown_exact : rdn q11EdgeS000G037082F02AtanRatio = q11EdgeS000G037082F02AtanDown := by
  have hBridge1 : q11EdgeS000G037082F02AtanRatio = N3.frac (82354336825000000000) (6135431212222234094381) := rfl
  have hInt2 : 0 < (6135431212222234094381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14758465673 : Int) * 6135431212222234094381 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2234109721907769316587 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((14758465673 : Int)+1) * 6135431212222234094381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3901321490314464777793 rfl
  have hBridge5 : (rdn q11EdgeS000G037082F02AtanRatio) = N3.frac (14758465673) 1099511627776 := root129_rdn_cert (14758465673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14758465673 : Int) * 1099511627776 = (14758465673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082F02AtanRatio) = q11EdgeS000G037082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082F02AtanUp_exact : rup q11EdgeS000G037082F02AtanRatio = q11EdgeS000G037082F02AtanUp := by
  have hBridge1 : q11EdgeS000G037082F02AtanRatio = N3.frac (82354336825000000000) (6135431212222234094381) := rfl
  have hInt2 : 0 < (6135431212222234094381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14758465674 : Int)-1) * 6135431212222234094381 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2234109721907769316586 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (14758465674 : Int) * 6135431212222234094381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3901321490314464777794 rfl
  have hBridge5 : (rup q11EdgeS000G037082F02AtanRatio) = N3.frac (14758465674) 1099511627776 := root129_rup_cert (14758465674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F02AtanUp = N3.frac (7379232837) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14758465674 : Int) * 549755813888 = (7379232837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082F02AtanRatio) = q11EdgeS000G037082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082F02AtanH0 : Rat := ((1278136932646165394350738254951650703676173954993403320075163710141411919982551234030050261852480200177009375779277225205379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G037082F02AtanH1 : Rat := ((352399766566521625844007148068385340935111922916135863449337287916592651262238735428765399232965229 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G037082F02AtanH2 : Rat := ((174895351873084804672529545223175800054856445932222965558244048423771953059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G037082F02AtanH3 : Rat := ((144668389527454288059789270919854108071608182922399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G037082F02AtanH4 : Rat := ((13296223704979730847681575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G037082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F02AtanP1 : Rat := ((217812309021119342929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G037082F02AtanP2 : Rat := ((47442201961111586696302652767752702299041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G037082F02AtanP3 : Rat := ((10333495554195991037498954483643986728918309008188893586831089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G037082F02AtanP4 : Rat := ((2250762526918900082685314900766350401610093434725873549473702600943875606989519681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G037082F02AtanP5 : Rat := ((490243783046414908407722203545742271059409927758763736848600098891316698063856768545883124452033685649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G037082F02AtanP6 : Rat := ((106781130368588311945276999359546921746804023303014474905186418700741129297613502249011917216290103193445338159681016925921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G037082F02AtanH6_exact : hsum (-q11EdgeS000G037082F02AtanDown ^ 2) 6 0 = q11EdgeS000G037082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge8 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (-217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082F02AtanH5_exact : hsum (-q11EdgeS000G037082F02AtanDown ^ 2) 5 1 = q11EdgeS000G037082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge8 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (-217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-217812309021119342929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH6)) = q11EdgeS000G037082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F02AtanDown ^ 2) 5 0 q11EdgeS000G037082F02AtanH6 q11EdgeS000G037082F02AtanH5 q11EdgeS000G037082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_04584b1bc2d06d35 : q11EdgeS000G037082F02AtanH4 = N3.frac (13296223704979730847681575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanH4_exact : hsum (-q11EdgeS000G037082F02AtanDown ^ 2) 4 2 = q11EdgeS000G037082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge8 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (-217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F02AtanH4 = N3.frac (13296223704979730847681575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04584b1bc2d06d35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-217812309021119342929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-217812309021119342929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH5) = N3.frac (-217812309021119342929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-217812309021119342929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296223704979730847681575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH5)) = N3.frac (13296223704979730847681575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296223704979730847681575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296223704979730847681575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH5)) = q11EdgeS000G037082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F02AtanDown ^ 2) 4 1 q11EdgeS000G037082F02AtanH5 q11EdgeS000G037082F02AtanH4 q11EdgeS000G037082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68116e474b7b7b2b : q11EdgeS000G037082F02AtanH3 = N3.frac (144668389527454288059789270919854108071608182922399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanH3_exact : hsum (-q11EdgeS000G037082F02AtanDown ^ 2) 3 3 = q11EdgeS000G037082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge8 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (-217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F02AtanH3 = N3.frac (144668389527454288059789270919854108071608182922399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68116e474b7b7b2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F02AtanH4 = N3.frac (13296223704979730847681575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04584b1bc2d06d35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-217812309021119342929 : Int) * (13296223704979730847681575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2896081186442977482218217008272982047019833175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH4) = N3.frac (-2896081186442977482218217008272982047019833175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2896081186442977482218217008272982047019833175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144668389527454288059789270919854108071608182922399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH4)) = N3.frac (144668389527454288059789270919854108071608182922399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144668389527454288059789270919854108071608182922399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144668389527454288059789270919854108071608182922399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH4)) = q11EdgeS000G037082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F02AtanDown ^ 2) 3 2 q11EdgeS000G037082F02AtanH4 q11EdgeS000G037082F02AtanH3 q11EdgeS000G037082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fefa9c44a01229bf : q11EdgeS000G037082F02AtanH2 = N3.frac (174895351873084804672529545223175800054856445932222965558244048423771953059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanH2_exact : hsum (-q11EdgeS000G037082F02AtanDown ^ 2) 2 4 = q11EdgeS000G037082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge8 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (-217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F02AtanH2 = N3.frac (174895351873084804672529545223175800054856445932222965558244048423771953059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fefa9c44a01229bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F02AtanH3 = N3.frac (144668389527454288059789270919854108071608182922399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68116e474b7b7b2b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-217812309021119342929 : Int) * (144668389527454288059789270919854108071608182922399 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-4501507995048791243381470074626602412891971692662259158993100839480953 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH3) = N3.frac (-4501507995048791243381470074626602412891971692662259158993100839480953) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-4501507995048791243381470074626602412891971692662259158993100839480953 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174895351873084804672529545223175800054856445932222965558244048423771953059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH3)) = N3.frac (174895351873084804672529545223175800054856445932222965558244048423771953059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174895351873084804672529545223175800054856445932222965558244048423771953059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174895351873084804672529545223175800054856445932222965558244048423771953059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH3)) = q11EdgeS000G037082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F02AtanDown ^ 2) 2 3 q11EdgeS000G037082F02AtanH3 q11EdgeS000G037082F02AtanH2 q11EdgeS000G037082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6442bcc289a991c1 : q11EdgeS000G037082F02AtanH1 = N3.frac (352399766566521625844007148068385340935111922916135863449337287916592651262238735428765399232965229) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanH1_exact : hsum (-q11EdgeS000G037082F02AtanDown ^ 2) 1 5 = q11EdgeS000G037082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge8 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (-217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F02AtanH1 = N3.frac (352399766566521625844007148068385340935111922916135863449337287916592651262238735428765399232965229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6442bcc289a991c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F02AtanH2 = N3.frac (174895351873084804672529545223175800054856445932222965558244048423771953059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fefa9c44a01229bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-217812309021119342929 : Int) * (174895351873084804672529545223175800054856445932222965558244048423771953059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-38094360428537751171433449590757974334323272711843591924577374073603491566955325023345111569811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH2) = N3.frac (-38094360428537751171433449590757974334323272711843591924577374073603491566955325023345111569811) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-38094360428537751171433449590757974334323272711843591924577374073603491566955325023345111569811 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352399766566521625844007148068385340935111922916135863449337287916592651262238735428765399232965229 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH2)) = N3.frac (352399766566521625844007148068385340935111922916135863449337287916592651262238735428765399232965229) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352399766566521625844007148068385340935111922916135863449337287916592651262238735428765399232965229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352399766566521625844007148068385340935111922916135863449337287916592651262238735428765399232965229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH2)) = q11EdgeS000G037082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F02AtanDown ^ 2) 1 4 q11EdgeS000G037082F02AtanH2 q11EdgeS000G037082F02AtanH1 q11EdgeS000G037082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a71648a32eacb2c5 : q11EdgeS000G037082F02AtanH0 = N3.frac (1278136932646165394350738254951650703676173954993403320075163710141411919982551234030050261852480200177009375779277225205379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanH0_exact : hsum (-q11EdgeS000G037082F02AtanDown ^ 2) 0 6 = q11EdgeS000G037082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge8 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (-217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F02AtanH0 = N3.frac (1278136932646165394350738254951650703676173954993403320075163710141411919982551234030050261852480200177009375779277225205379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a71648a32eacb2c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F02AtanH1 = N3.frac (352399766566521625844007148068385340935111922916135863449337287916592651262238735428765399232965229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6442bcc289a991c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-217812309021119342929 : Int) * (352399766566521625844007148068385340935111922916135863449337287916592651262238735428765399232965229 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-76757006854357528941735189840174117030412457062318776012671346208652915785157311624188021188026383762694347232784015741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH1) = N3.frac (-76757006854357528941735189840174117030412457062318776012671346208652915785157311624188021188026383762694347232784015741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-76757006854357528941735189840174117030412457062318776012671346208652915785157311624188021188026383762694347232784015741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278136932646165394350738254951650703676173954993403320075163710141411919982551234030050261852480200177009375779277225205379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH1)) = N3.frac (1278136932646165394350738254951650703676173954993403320075163710141411919982551234030050261852480200177009375779277225205379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278136932646165394350738254951650703676173954993403320075163710141411919982551234030050261852480200177009375779277225205379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278136932646165394350738254951650703676173954993403320075163710141411919982551234030050261852480200177009375779277225205379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F02AtanDown ^ 2)) * q11EdgeS000G037082F02AtanH1)) = q11EdgeS000G037082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F02AtanDown ^ 2) 0 5 q11EdgeS000G037082F02AtanH1 q11EdgeS000G037082F02AtanH0 q11EdgeS000G037082F02AtanH1_exact hBridge33
theorem q11EdgeS000G037082F02AtanP0_exact : (q11EdgeS000G037082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_48d06d4cc72ac788 : q11EdgeS000G037082F02AtanP1 = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanP1_exact : (q11EdgeS000G037082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G037082F02AtanP1 = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48d06d4cc72ac788
  have hBridge2 : q11EdgeS000G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge10 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (217812309021119342929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F02AtanP0 * (q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217812309021119342929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (217812309021119342929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F02AtanP0 * (q11EdgeS000G037082F02AtanDown ^ 2)) = q11EdgeS000G037082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02AtanDown ^ 2) 0 q11EdgeS000G037082F02AtanP0 q11EdgeS000G037082F02AtanP1 q11EdgeS000G037082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f483276734c5ea1 : q11EdgeS000G037082F02AtanP2 = N3.frac (47442201961111586696302652767752702299041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanP2_exact : (q11EdgeS000G037082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G037082F02AtanP2 = N3.frac (47442201961111586696302652767752702299041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f483276734c5ea1
  have hBridge2 : q11EdgeS000G037082F02AtanP1 = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48d06d4cc72ac788
  have hBridge3 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge10 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217812309021119342929 : Int) * (217812309021119342929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47442201961111586696302652767752702299041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F02AtanP1 * (q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (47442201961111586696302652767752702299041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47442201961111586696302652767752702299041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47442201961111586696302652767752702299041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F02AtanP1 * (q11EdgeS000G037082F02AtanDown ^ 2)) = q11EdgeS000G037082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02AtanDown ^ 2) 1 q11EdgeS000G037082F02AtanP1 q11EdgeS000G037082F02AtanP2 q11EdgeS000G037082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1651f4ba5e6a3940 : q11EdgeS000G037082F02AtanP3 = N3.frac (10333495554195991037498954483643986728918309008188893586831089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanP3_exact : (q11EdgeS000G037082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G037082F02AtanP3 = N3.frac (10333495554195991037498954483643986728918309008188893586831089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1651f4ba5e6a3940
  have hBridge2 : q11EdgeS000G037082F02AtanP2 = N3.frac (47442201961111586696302652767752702299041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f483276734c5ea1
  have hBridge3 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge10 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47442201961111586696302652767752702299041 : Int) * (217812309021119342929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10333495554195991037498954483643986728918309008188893586831089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F02AtanP2 * (q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (10333495554195991037498954483643986728918309008188893586831089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10333495554195991037498954483643986728918309008188893586831089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10333495554195991037498954483643986728918309008188893586831089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F02AtanP2 * (q11EdgeS000G037082F02AtanDown ^ 2)) = q11EdgeS000G037082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02AtanDown ^ 2) 2 q11EdgeS000G037082F02AtanP2 q11EdgeS000G037082F02AtanP3 q11EdgeS000G037082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4bfb186edcbabbe : q11EdgeS000G037082F02AtanP4 = N3.frac (2250762526918900082685314900766350401610093434725873549473702600943875606989519681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanP4_exact : (q11EdgeS000G037082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G037082F02AtanP4 = N3.frac (2250762526918900082685314900766350401610093434725873549473702600943875606989519681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4bfb186edcbabbe
  have hBridge2 : q11EdgeS000G037082F02AtanP3 = N3.frac (10333495554195991037498954483643986728918309008188893586831089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1651f4ba5e6a3940
  have hBridge3 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge10 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10333495554195991037498954483643986728918309008188893586831089 : Int) * (217812309021119342929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2250762526918900082685314900766350401610093434725873549473702600943875606989519681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F02AtanP3 * (q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (2250762526918900082685314900766350401610093434725873549473702600943875606989519681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2250762526918900082685314900766350401610093434725873549473702600943875606989519681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2250762526918900082685314900766350401610093434725873549473702600943875606989519681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F02AtanP3 * (q11EdgeS000G037082F02AtanDown ^ 2)) = q11EdgeS000G037082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02AtanDown ^ 2) 3 q11EdgeS000G037082F02AtanP3 q11EdgeS000G037082F02AtanP4 q11EdgeS000G037082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f72d3d06a9616c1 : q11EdgeS000G037082F02AtanP5 = N3.frac (490243783046414908407722203545742271059409927758763736848600098891316698063856768545883124452033685649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanP5_exact : (q11EdgeS000G037082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G037082F02AtanP5 = N3.frac (490243783046414908407722203545742271059409927758763736848600098891316698063856768545883124452033685649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f72d3d06a9616c1
  have hBridge2 : q11EdgeS000G037082F02AtanP4 = N3.frac (2250762526918900082685314900766350401610093434725873549473702600943875606989519681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4bfb186edcbabbe
  have hBridge3 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge10 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2250762526918900082685314900766350401610093434725873549473702600943875606989519681 : Int) * (217812309021119342929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (490243783046414908407722203545742271059409927758763736848600098891316698063856768545883124452033685649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F02AtanP4 * (q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (490243783046414908407722203545742271059409927758763736848600098891316698063856768545883124452033685649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (490243783046414908407722203545742271059409927758763736848600098891316698063856768545883124452033685649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (490243783046414908407722203545742271059409927758763736848600098891316698063856768545883124452033685649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F02AtanP4 * (q11EdgeS000G037082F02AtanDown ^ 2)) = q11EdgeS000G037082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02AtanDown ^ 2) 4 q11EdgeS000G037082F02AtanP4 q11EdgeS000G037082F02AtanP5 q11EdgeS000G037082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a88b90cc8e755ac0 : q11EdgeS000G037082F02AtanP6 = N3.frac (106781130368588311945276999359546921746804023303014474905186418700741129297613502249011917216290103193445338159681016925921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanP6_exact : (q11EdgeS000G037082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G037082F02AtanP6 = N3.frac (106781130368588311945276999359546921746804023303014474905186418700741129297613502249011917216290103193445338159681016925921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a88b90cc8e755ac0
  have hBridge2 : q11EdgeS000G037082F02AtanP5 = N3.frac (490243783046414908407722203545742271059409927758763736848600098891316698063856768545883124452033685649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f72d3d06a9616c1
  have hBridge3 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14758465673 : Int) * (14758465673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217812309021119342929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F02AtanDown ^ 2) = (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanDown) := pow_two q11EdgeS000G037082F02AtanDown
  have hBridge10 : (q11EdgeS000G037082F02AtanDown ^ 2) = N3.frac (217812309021119342929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (490243783046414908407722203545742271059409927758763736848600098891316698063856768545883124452033685649 : Int) * (217812309021119342929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (106781130368588311945276999359546921746804023303014474905186418700741129297613502249011917216290103193445338159681016925921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F02AtanP5 * (q11EdgeS000G037082F02AtanDown ^ 2)) = N3.frac (106781130368588311945276999359546921746804023303014474905186418700741129297613502249011917216290103193445338159681016925921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106781130368588311945276999359546921746804023303014474905186418700741129297613502249011917216290103193445338159681016925921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (106781130368588311945276999359546921746804023303014474905186418700741129297613502249011917216290103193445338159681016925921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F02AtanP5 * (q11EdgeS000G037082F02AtanDown ^ 2)) = q11EdgeS000G037082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F02AtanDown ^ 2) 5 q11EdgeS000G037082F02AtanP5 q11EdgeS000G037082F02AtanP6 q11EdgeS000G037082F02AtanP5_exact hBridge19
def q11EdgeS000G037082F02AtanSeries : QI := ⟨((296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Rat) / (6435 * 2 ^ 520)), ((296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G037082F02AtanShifted : QI := ⟨((296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Rat) / (6435 * 2 ^ 520)), ((296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G037082F02AtanPositive : QI := ⟨((656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901 : Rat) / (122737884521484375 * 2 ^ 520)), ((656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G037082F02AtanValue : QI := ⟨((1712351246753 : Rat) / 1099511627776), ((1712351246755 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_32620730ea66a853 : q11EdgeS000G037082F02AtanSeries.lo = N3.frac (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0687ca5d8c1629e1 : q11EdgeS000G037082F02AtanSeries.hi = N3.frac (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanSeries_exact : atser q11EdgeS000G037082F02AtanRatio = q11EdgeS000G037082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082F02AtanRatio q11EdgeS000G037082F02AtanDown q11EdgeS000G037082F02AtanUp q11EdgeS000G037082F02AtanH0 q11EdgeS000G037082F02AtanP6 q11EdgeS000G037082F02AtanSeries
    q11EdgeS000G037082F02AtanDown_exact q11EdgeS000G037082F02AtanUp_exact q11EdgeS000G037082F02AtanH0_exact q11EdgeS000G037082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F02AtanDown = N3.frac (14758465673) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082F02AtanUp = N3.frac (7379232837) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G037082F02AtanH0 = N3.frac (1278136932646165394350738254951650703676173954993403320075163710141411919982551234030050261852480200177009375779277225205379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a71648a32eacb2c5
  have hBridge7 : q11EdgeS000G037082F02AtanP6 = N3.frac (106781130368588311945276999359546921746804023303014474905186418700741129297613502249011917216290103193445338159681016925921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a88b90cc8e755ac0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14758465673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14758465673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (14758465673 : Int) * (1278136932646165394350738254951650703676173954993403320075163710141411919982551234030050261852480200177009375779277225205379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (18863340045851945027605878657911859184891108222746789840773535395977349796815505146396286240014490424224561396237620552944276346455067 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanH0) = N3.frac (18863340045851945027605878657911859184891108222746789840773535395977349796815505146396286240014490424224561396237620552944276346455067) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14758465673 : Int) * (106781130368588311945276999359546921746804023303014474905186418700741129297613502249011917216290103193445338159681016925921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1575925647068948439313386449524316229433024375375831205310313690060693216398083473763350678404535204390090701831529280930937062409833 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanP6) = N3.frac (1575925647068948439313386449524316229433024375375831205310313690060693216398083473763350678404535204390090701831529280930937062409833) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1575925647068948439313386449524316229433024375375831205310313690060693216398083473763350678404535204390090701831529280930937062409833 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1575925647068948439313386449524316229433024375375831205310313690060693216398083473763350678404535204390090701831529280930937062409833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanP6) / (13 : Rat)) = N3.frac (1575925647068948439313386449524316229433024375375831205310313690060693216398083473763350678404535204390090701831529280930937062409833) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((18863340045851945027605878657911859184891108222746789840773535395977349796815505146396286240014490424224561396237620552944276346455067 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1575925647068948439313386449524316229433024375375831205310313690060693216398083473763350678404535204390090701831529280930937062409833 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanH0) - ((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanP6) / (13 : Rat))) = N3.frac (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((18863340045851945027605878657911859184891108222746789840773535395977349796815505146396286240014490424224561396237620552944276346455067 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1575925647068948439313386449524316229433024375375831205310313690060693216398083473763350678404535204390090701831529280930937062409833 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (296456924732813251157730402682489166538596126823981382511282604671266767220923690849853843651923146813152677875703165704345521817907964678557518184111740986631 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanH0) + ((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanP6) / (13 : Rat))) = N3.frac (296456924732813251157730402682489166538596126823981382511282604671266767220923690849853843651923146813152677875703165704345521817907964678557518184111740986631) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7379232837 : Int) * 1099511627776 - (14758465673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G037082F02AtanUp - q11EdgeS000G037082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((296456924732813251157730402682489166538596126823981382511282604671266767220923690849853843651923146813152677875703165704345521817907964678557518184111740986631 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanH0) + ((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F02AtanUp - q11EdgeS000G037082F02AtanDown)) = N3.frac (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082F02AtanSeries.lo = N3.frac (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32620730ea66a853
  have hBridge52 : q11EdgeS000G037082F02AtanSeries.hi = N3.frac (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0687ca5d8c1629e1
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanH0) - ((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanP6) / (13 : Rat))) = q11EdgeS000G037082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanH0) + ((q11EdgeS000G037082F02AtanDown * q11EdgeS000G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F02AtanUp - q11EdgeS000G037082F02AtanDown)) = q11EdgeS000G037082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_33dd7b9002fb8ee4 : q11EdgeS000G037082F02AtanShifted.lo = N3.frac (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_724ef6ff32ad1128 : q11EdgeS000G037082F02AtanShifted.hi = N3.frac (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanShifted_exact : atanS q11EdgeS000G037082F02AtanReduced = q11EdgeS000G037082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082F02AtanReduced q11EdgeS000G037082F02AtanRatio q11EdgeS000G037082F02AtanIndex q11EdgeS000G037082F02AtanSeries q11EdgeS000G037082F02AtanShifted
    q11EdgeS000G037082F02AtanIndex_exact q11EdgeS000G037082F02AtanRatio_exact q11EdgeS000G037082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F02AtanSeries.lo = N3.frac (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32620730ea66a853
  have hBridge5 : q11EdgeS000G037082F02AtanSeries.hi = N3.frac (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0687ca5d8c1629e1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082F02AtanSeries.lo) = N3.frac (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082F02AtanSeries.hi) = N3.frac (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082F02AtanShifted.lo = N3.frac (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33dd7b9002fb8ee4
  have hBridge17 : q11EdgeS000G037082F02AtanShifted.hi = N3.frac (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_724ef6ff32ad1128
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082F02AtanSeries.lo) = q11EdgeS000G037082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082F02AtanSeries.hi) = q11EdgeS000G037082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3f5340681eb3842b : q11EdgeS000G037082F02AtanPositive.lo = N3.frac (656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a926c012069bc3dc : q11EdgeS000G037082F02AtanPositive.hi = N3.frac (656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F02AtanPositive_exact : atanP q11EdgeS000G037082F02AtanMagnitude = q11EdgeS000G037082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082F02AtanMagnitude q11EdgeS000G037082F02AtanReduced q11EdgeS000G037082F02AtanShifted q11EdgeS000G037082F02AtanPositive
    q11EdgeS000G037082F02AtanReduced_exact q11EdgeS000G037082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F02AtanMagnitude = N3.frac (6135431212222234094381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (6135431212222234094381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6053076875397234094380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082F02AtanShifted.lo = N3.frac (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33dd7b9002fb8ee4
  have hBridge24 : q11EdgeS000G037082F02AtanShifted.hi = N3.frac (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_724ef6ff32ad1128
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (296456924752901703079013812691429744712315152001473611559331694027045442256112957989159035417397316586366248710116652006111773436240172402053738300057718269191 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F02AtanShifted.hi) = N3.frac (656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (296456924732813251157728842516098568279641206571396353438215465977135145148030433639300683565638912710513652158531545214493175628113151464569396556419955251961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F02AtanShifted.lo) = N3.frac (656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082F02AtanPositive.lo = N3.frac (656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f5340681eb3842b
  have hBridge46 : q11EdgeS000G037082F02AtanPositive.hi = N3.frac (656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a926c012069bc3dc
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F02AtanShifted.hi) = q11EdgeS000G037082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F02AtanShifted.lo) = q11EdgeS000G037082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082F02AtanValue_exact : atanI q11EdgeS000G037082F02AtanArgument = q11EdgeS000G037082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082F02AtanArgument q11EdgeS000G037082F02AtanMagnitude q11EdgeS000G037082F02AtanPositive q11EdgeS000G037082F02AtanValue
    q11EdgeS000G037082F02AtanMagnitude_exact q11EdgeS000G037082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F02AtanArgument = N3.frac (6135431212222234094381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (6135431212222234094381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6135431212222234094381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F02AtanPositive.lo = N3.frac (656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f5340681eb3842b
  have hBridge10 : q11EdgeS000G037082F02AtanPositive.hi = N3.frac (656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a926c012069bc3dc
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1712351246753 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 360143775828768960807943322382532610196675157518780480383015255466774690731493730955327048152447599666294533759147272004878936116610411732396675841067377508587535535676850176 rfl
  have hInt13 : (656099046569147459757342362623176226781425921192181513494006757876645071724131411129905435437425312528938218945106592176165506319987049674774214281251300835793771558299874901 : Int) * 1099511627776 < ((1712351246753 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61141595407464497862754191599179400693606673806961958023484343607197728865787884258149812729896265359024582488069709134007324800845038353566705659685313691412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G037082F02AtanPositive.lo) = N3.frac (1712351246753) 1099511627776 := root129_rdn_cert (1712351246753 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1712351246755 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 360143778144842501299444579453036123128910607371309517351597133121166060968327525297720544960866125480756529555274831965221214139454199575335979691315559523696921888300204031 rfl
  have hInt17 : (656099046569530616572522614746678621652612087469786554454393764034347817598187577878896558213736580298072249759672751556979407309855928406333138798417118182835183619612232107 : Int) * 1099511627776 ≤ (1712351246755 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61141593091390957371252934528675887761371223954432921054902465952806358628954089915756315921477739544562586691942149173665046778001250510627401809437131676303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G037082F02AtanPositive.hi) = N3.frac (1712351246755) 1099511627776 := root129_rup_cert (1712351246755 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082F02AtanValue.lo = N3.frac (1712351246753) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G037082F02AtanValue.hi = N3.frac (1712351246755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712351246753 : Int) * 1099511627776 = (1712351246753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082F02AtanPositive.lo) = q11EdgeS000G037082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712351246755 : Int) * 1099511627776 = (1712351246755 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082F02AtanPositive.hi) = q11EdgeS000G037082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082F02 : EV := ⟨⟨((3295266421657 : Rat) / 1099511627776), ((1647633210883 : Rat) / 549755813888)⟩, ⟨((3496885711739 : Rat) / 2199023255552), ((3496885711783 : Rat) / 2199023255552)⟩, ⟨((1712351246753 : Rat) / 1099511627776), ((1712351246755 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G037082F02AtU_exact : edge q11EdgeS000G037082F02U q11EdgeS000G037082Y = q11EdgeS000G037082F02 := by
  refine q11Edge082_exact q11EdgeS000G037082F02U q11EdgeS000G037082Y q11EdgeS000G037082F02LogArgument q11EdgeS000G037082F02AtanArgument q11EdgeS000G037082F02LogValue q11EdgeS000G037082F02AtanValue q11EdgeS000G037082F02
    q11EdgeS000G037082F02LogArgument_exact q11EdgeS000G037082F02AtanArgument_exact q11EdgeS000G037082F02LogValue_exact q11EdgeS000G037082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F02U = N3.frac (6135431212222234094381) (1251034646447456845000) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (1251034646447456845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251034646447456844999 rfl
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (6135431212222234094381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6135431212222234094381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082F02LogValue.lo = N3.frac (3496885711739) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082F02LogValue.hi = N3.frac (3496885711783) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496885711739 : Int) * (2199023255552 : Int) = (3496885711739 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.lo) = N3.frac (3496885711739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496885711783 : Int) * (2199023255552 : Int) = (3496885711783 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.hi) = N3.frac (3496885711783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082F02AtanValue.lo = N3.frac (1712351246753) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G037082F02AtanValue.hi = N3.frac (1712351246755) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496885711739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297862456187 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297862456187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6135431212222234094381 : Int) * (1297862456187 : Int) * (2751054281039231862602926653440000 : Int) = (7962945822861131596225818235385247 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.lo) - (1 : Rat))) = N3.frac (7962945822861131596225818235385247) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (1712351246753 : Int) * (4298522314123799785317072896 : Int) = (440686097930641404935078125 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082F02AtanValue.lo) = N3.frac (440686097930641404935078125) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7962945822861131596225818235385247 : Int) * 4298522314123799785317072896 + (440686097930641404935078125 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (8244984925536742095384268235385247 : Int) * 2751054281039231862602926653440000 * 4298522314123799785317072896 := rfl
  have hBridge57 : ((q11EdgeS000G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F02AtanValue.lo)) = N3.frac (8244984925536742095384268235385247) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496885711783 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297862456231 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297862456231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6135431212222234094381 : Int) * (1297862456231 : Int) * (2751054281039231862602926653440000 : Int) = (7962945823131090569563596535538011 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.hi) - (1 : Rat))) = N3.frac (7962945823131090569563596535538011) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (104842007661556092324806656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (1712351246755 : Int) * (104842007661556092324806656 : Int) = (10748441412955027305859375 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082F02AtanValue.hi) = N3.frac (10748441412955027305859375) (104842007661556092324806656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (104842007661556092324806656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7962945823131090569563596535538011 : Int) * 104842007661556092324806656 + (10748441412955027305859375 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (8244984925807030486069346535538011 : Int) * 2751054281039231862602926653440000 * 104842007661556092324806656 := rfl
  have hBridge77 : ((q11EdgeS000G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F02AtanValue.hi)) = N3.frac (8244984925807030486069346535538011) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3295266421657 : Int) * 2751054281039231862602926653440000 ≤ (8244984925536742095384268235385247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1165048680372632574185101875740672 rfl
  have hInt80 : (8244984925536742095384268235385247 : Int) * 1099511627776 < ((3295266421657 : Int)+1) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1586005600666599288417824777699327 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F02AtanValue.lo))) = N3.frac (3295266421657) 1099511627776 := root129_rdn_cert (3295266421657 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3295266421766 : Int)-1) * 2751054281039231862602926653440000 < (8244984925807030486069346535538011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1236414739241469008049678409793535 rfl
  have hInt84 : (8244984925807030486069346535538011 : Int) * 1099511627776 ≤ (3295266421766 : Int) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1514639541797762854553248243646464 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F02AtanValue.hi))) = N3.frac (3295266421766) 1099511627776 := root129_rup_cert (3295266421766 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082F02.g.lo = N3.frac (3295266421657) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3295266421657 : Int) * 1099511627776 = (3295266421657 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F02AtanValue.lo))) = q11EdgeS000G037082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082F02.g.hi = N3.frac (1647633210883) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3295266421766 : Int) * 549755813888 = (1647633210883 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F02AtanValue.hi))) = q11EdgeS000G037082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082F02.l.lo = N3.frac (3496885711739) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496885711739 : Int) * 2199023255552 = (3496885711739 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.lo) = q11EdgeS000G037082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082F02.l.hi = N3.frac (3496885711783) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496885711783 : Int) * 2199023255552 = (3496885711783 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F02LogValue.hi) = q11EdgeS000G037082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082F02.a.lo = N3.frac (1712351246753) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712351246753 : Int) * 1099511627776 = (1712351246753 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G037082F02AtanValue.lo = q11EdgeS000G037082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082F02.a.hi = N3.frac (1712351246755) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712351246755 : Int) * 1099511627776 = (1712351246755 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G037082F02AtanValue.hi = q11EdgeS000G037082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082F02_exact : edge (q11EdgeS000G037082X + frequencyEdge 2) q11EdgeS000G037082Y = q11EdgeS000G037082F02 := by
  rw [q11EdgeS000G037082F02U_exact]
  exact q11EdgeS000G037082F02AtU_exact

end Li2Lean.P0.Q11Data
end
