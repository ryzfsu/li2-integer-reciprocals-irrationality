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
def q11EdgeS000G037082P04U : Rat := ((2069568611267999348131 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082P04LogArgument : Rat := ((4289896473539640949473206882680640933193161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082P04AtanArgument : Rat := ((2069568611267999348131 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082P04U_exact : q11EdgeS000G037082X - pinnedEdge 4 = q11EdgeS000G037082P04U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 32 - (24 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (2069568611267999348131 : Int) * 1251034646447456845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G037082X - pinnedEdge 4) = N3.frac (2069568611267999348131) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082P04U = N3.frac (2069568611267999348131) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2069568611267999348131 : Int) * 1251034646447456845000 = (2069568611267999348131 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X - pinnedEdge 4) = q11EdgeS000G037082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082P04LogArgument_exact : q11EdgeS000G037082P04U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082P04LogArgument := by
  have hBridge1 : q11EdgeS000G037082P04U = N3.frac (2069568611267999348131) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069568611267999348131 : Int) * (2069568611267999348131 : Int) * (1565087686611913347569921368137354025000000 : Int) = (4283114236745755398392581882680640933193161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082P04U * q11EdgeS000G037082P04U) = N3.frac (4283114236745755398392581882680640933193161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04U ^ 2) = (q11EdgeS000G037082P04U * q11EdgeS000G037082P04U) := pow_two q11EdgeS000G037082P04U
  have hBridge8 : (q11EdgeS000G037082P04U ^ 2) = N3.frac (4283114236745755398392581882680640933193161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4283114236745755398392581882680640933193161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (4289896473539640949473206882680640933193161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082P04U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (4289896473539640949473206882680640933193161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082P04LogArgument = N3.frac (4289896473539640949473206882680640933193161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4289896473539640949473206882680640933193161 : Int) * 1565087686611913347569921368137354025000000 = (4289896473539640949473206882680640933193161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082P04U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082P04AtanArgument_exact : q11EdgeS000G037082P04U / q11EdgeS000G037082Y = q11EdgeS000G037082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G037082P04U = N3.frac (2069568611267999348131) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2069568611267999348131 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (2069568611267999348131 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082P04U / q11EdgeS000G037082Y) = N3.frac (2069568611267999348131) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082P04AtanArgument = N3.frac (2069568611267999348131) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2069568611267999348131 : Int) * 82354336825000000000 = (2069568611267999348131 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082P04U / q11EdgeS000G037082Y) = q11EdgeS000G037082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082P04LogK : Int := 2
def q11EdgeS000G037082P04LogDown : Rat := ((753438784127 : Rat) / 1099511627776)
def q11EdgeS000G037082P04LogUp : Rat := ((5886240501 : Rat) / 8589934592)
def q11EdgeS000G037082P04LogY : Rat := ((-346072843649 : Rat) / 1852950411903)
theorem q11EdgeS000G037082P04LogK_exact : logRed q11EdgeS000G037082P04LogArgument = q11EdgeS000G037082P04LogK := by
  have hBridge1 : q11EdgeS000G037082P04LogArgument = N3.frac (4289896473539640949473206882680640933193161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (614621860041215816585434219778967931856441 : Int) * 4289896473539640949473206882680640933193161 + (-1684675032910783090376569870060347647416431 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082P04LogArgument.num = (4289896473539640949473206882680640933193161 : Int) ∧ q11EdgeS000G037082P04LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (614621860041215816585434219778967931856441) (-1684675032910783090376569870060347647416431) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4289896473539640949473206882680640933193161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4289896473539640949473206882680640933193161 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4289896473539640949473206882680640933193161 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3130175373223826695139842736274708050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4289896473539640949473206882680640933193161 : Int) * 1 * (3130175373223826695139842736274708050000000 : Int) = (4289896473539640949473206882680640933193161 : Int) * 1565087686611913347569921368137354025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082P04LogArgument / pow2z (1 : Int)) = N3.frac (4289896473539640949473206882680640933193161) (3130175373223826695139842736274708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3130175373223826695139842736274708050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3130175373223826695139842736274708049999999 rfl
  have hInt41 : (4 : Int) * 3130175373223826695139842736274708050000000 < (4289896473539640949473206882680640933193161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348987927723616067860249702943090599579482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G037082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G037082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4289896473539640949473206882680640933193161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G037082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G037082P04LogDown_exact : rdn (q11EdgeS000G037082P04LogArgument / pow2z q11EdgeS000G037082P04LogK) = q11EdgeS000G037082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P04LogArgument = N3.frac (4289896473539640949473206882680640933193161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6260350746447653390279685472549416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4289896473539640949473206882680640933193161 : Int) * 1 * (6260350746447653390279685472549416100000000 : Int) = (4289896473539640949473206882680640933193161 : Int) * 1565087686611913347569921368137354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P04LogArgument / pow2z q11EdgeS000G037082P04LogK) = N3.frac (4289896473539640949473206882680640933193161) (6260350746447653390279685472549416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6260350746447653390279685472549416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753438784127 : Int) * 6260350746447653390279685472549416100000000 ≤ (4289896473539640949473206882680640933193161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15897993216246369380673510389875840839936 rfl
  have hInt18 : (4289896473539640949473206882680640933193161 : Int) * 1099511627776 < ((753438784127 : Int)+1) * 6260350746447653390279685472549416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6244452753231407020899011962159540259160063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082P04LogArgument / pow2z q11EdgeS000G037082P04LogK)) = N3.frac (753438784127) 1099511627776 := root129_rdn_cert (753438784127 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P04LogDown = N3.frac (753438784127) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753438784127 : Int) * 1099511627776 = (753438784127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082P04LogArgument / pow2z q11EdgeS000G037082P04LogK)) = q11EdgeS000G037082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P04LogUp_exact : rup (q11EdgeS000G037082P04LogArgument / pow2z q11EdgeS000G037082P04LogK) = q11EdgeS000G037082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P04LogArgument = N3.frac (4289896473539640949473206882680640933193161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6260350746447653390279685472549416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4289896473539640949473206882680640933193161 : Int) * 1 * (6260350746447653390279685472549416100000000 : Int) = (4289896473539640949473206882680640933193161 : Int) * 1565087686611913347569921368137354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P04LogArgument / pow2z q11EdgeS000G037082P04LogK) = N3.frac (4289896473539640949473206882680640933193161) (6260350746447653390279685472549416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6260350746447653390279685472549416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753438784128 : Int)-1) * 6260350746447653390279685472549416100000000 < (4289896473539640949473206882680640933193161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15897993216246369380673510389875840839935 rfl
  have hInt18 : (4289896473539640949473206882680640933193161 : Int) * 1099511627776 ≤ (753438784128 : Int) * 6260350746447653390279685472549416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6244452753231407020899011962159540259160064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082P04LogArgument / pow2z q11EdgeS000G037082P04LogK)) = N3.frac (753438784128) 1099511627776 := root129_rup_cert (753438784128 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P04LogUp = N3.frac (5886240501) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753438784128 : Int) * 8589934592 = (5886240501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082P04LogArgument / pow2z q11EdgeS000G037082P04LogK)) = q11EdgeS000G037082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P04LogY_exact : logCoordinate q11EdgeS000G037082P04LogDown = q11EdgeS000G037082P04LogY := by
  have hBridge1 : q11EdgeS000G037082P04LogDown = N3.frac (753438784127) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753438784127 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346072843649 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082P04LogDown - (1 : Rat)) = N3.frac (-346072843649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753438784127 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852950411903 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082P04LogDown + (1 : Rat)) = N3.frac (1852950411903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346072843649 : Int) * 1099511627776 * (1852950411903 : Int) = (-346072843649 : Int) * 1099511627776 * (1852950411903 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082P04LogDown - (1 : Rat)) / (q11EdgeS000G037082P04LogDown + (1 : Rat))) = N3.frac (-346072843649) (1852950411903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082P04LogDown = ((q11EdgeS000G037082P04LogDown - (1 : Rat)) / (q11EdgeS000G037082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082P04LogDown = N3.frac (-346072843649) (1852950411903) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt23 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346072843649 : Int) * 1852950411903 = (-346072843649 : Int) * 1852950411903 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082P04LogDown = q11EdgeS000G037082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082P04LogH0 : Rat := ((20653038362142958582682028346744193192469382314109988013713800214224137317181160428415479890222156513410454156036093057755052 : Rat) / 20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985)
def q11EdgeS000G037082P04LogH1 : Rat := ((2024095759787097164153050491072802999263176765488284443257060577937212071922064804406782114237895667 : Rat) / 5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665)
def q11EdgeS000G037082P04LogH2 : Rat := ((355151632842060280427033123340611984048606534226212694827697363982179727712 : Rat) / 1731414308274802692078612985693948418936609135752968959897992984479769984185)
def q11EdgeS000G037082P04LogH3 : Rat := ((14810114049015609254460412404116487966890841786175 : Rat) / 100856386425136043432406133074622387893779468416293)
def q11EdgeS000G037082P04LogH4 : Rat := ((479575002922076762982868 : Rat) / 4196408613187385667210611)
def q11EdgeS000G037082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P04LogP1 : Rat := ((119766413111305199635201 : Rat) / 3433425228971497364081409)
def q11EdgeS000G037082P04LogP2 : Rat := ((14343993709547818029502712073857948823478310401 : Rat) / 11788408802937979102489028541189629753818379425281)
def q11EdgeS000G037082P04LogP3 : Rat := ((1717928676283667100777555232945828400704181323584073774989321044025601 : Rat) / 40474620193436946048590952912326066936180473303316157504108926909916700929)
def q11EdgeS000G037082P04LogP4 : Rat := ((205750155539547373419027461365161756883397119109910608267145500426156159566361996885704780801 : Rat) / 138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961)
def q11EdgeS000G037082P04LogP5 : Rat := ((24641958126064730695271442313409699903556335714035995575450198916250697977905796988322527055600494479103246868576001 : Rat) / 477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049)
def q11EdgeS000G037082P04LogP6 : Rat := ((2951278936797752669807555087766540804933590717109658485756012766915815836044540631318653895847302487674453944842307985528253152095543411201 : Rat) / 1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041)
theorem q11EdgeS000G037082P04LogH6_exact : hsum (q11EdgeS000G037082P04LogY ^ 2) 6 0 = q11EdgeS000G037082P04LogH6 := by
  have hBridge1 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt2 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge6 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge8 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082P04LogH5_exact : hsum (q11EdgeS000G037082P04LogY ^ 2) 5 1 = q11EdgeS000G037082P04LogH5 := by
  have hBridge1 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt2 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge6 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge8 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119766413111305199635201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3433425228971497364081409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH6)) = q11EdgeS000G037082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 5 0 q11EdgeS000G037082P04LogH6 q11EdgeS000G037082P04LogH5 q11EdgeS000G037082P04LogH6_exact hBridge32
theorem q11EdgeS000G037082P04LogH4_exact : hsum (q11EdgeS000G037082P04LogY ^ 2) 4 2 = q11EdgeS000G037082P04LogH4 := by
  have hBridge1 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt2 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge6 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge8 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P04LogH4 = N3.frac (479575002922076762982868) (4196408613187385667210611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37767677518686471004895499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119766413111305199635201 : Int) * (1 : Int) * (37767677518686471004895499 : Int) = (119766413111305199635201 : Int) * 3433425228971497364081409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH5) = N3.frac (119766413111305199635201) (37767677518686471004895499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37767677518686471004895499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4196408613187385667210611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37767677518686471004895499 + (119766413111305199635201 : Int) * 9) * (4196408613187385667210611 : Int) = (479575002922076762982868 : Int) * 9 * 37767677518686471004895499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH5)) = N3.frac (479575002922076762982868) (4196408613187385667210611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4196408613187385667210611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4196408613187385667210611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (479575002922076762982868 : Int) * 4196408613187385667210611 = (479575002922076762982868 : Int) * 4196408613187385667210611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH5)) = q11EdgeS000G037082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 4 1 q11EdgeS000G037082P04LogH5 q11EdgeS000G037082P04LogH4 q11EdgeS000G037082P04LogH5_exact hBridge32
theorem q11EdgeS000G037082P04LogH3_exact : hsum (q11EdgeS000G037082P04LogY ^ 2) 3 3 = q11EdgeS000G037082P04LogH3 := by
  have hBridge1 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt2 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge6 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge8 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P04LogH3 = N3.frac (14810114049015609254460412404116487966890841786175) (100856386425136043432406133074622387893779468416293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P04LogH4 = N3.frac (479575002922076762982868) (4196408613187385667210611) := rfl
  have hInt19 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4196408613187385667210611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14408055203590863347486590439231769699111352630899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119766413111305199635201 : Int) * (479575002922076762982868 : Int) * (14408055203590863347486590439231769699111352630899 : Int) = (57436977917820843853403137840674038254212736468 : Int) * 3433425228971497364081409 * 4196408613187385667210611 := rfl
  have hBridge23 : ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH4) = N3.frac (57436977917820843853403137840674038254212736468) (14408055203590863347486590439231769699111352630899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14408055203590863347486590439231769699111352630899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100856386425136043432406133074622387893779468416293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14408055203590863347486590439231769699111352630899 + (57436977917820843853403137840674038254212736468 : Int) * 7) * (100856386425136043432406133074622387893779468416293 : Int) = (14810114049015609254460412404116487966890841786175 : Int) * 7 * 14408055203590863347486590439231769699111352630899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH4)) = N3.frac (14810114049015609254460412404116487966890841786175) (100856386425136043432406133074622387893779468416293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100856386425136043432406133074622387893779468416293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100856386425136043432406133074622387893779468416293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14810114049015609254460412404116487966890841786175 : Int) * 100856386425136043432406133074622387893779468416293 = (14810114049015609254460412404116487966890841786175 : Int) * 100856386425136043432406133074622387893779468416293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH4)) = q11EdgeS000G037082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 3 2 q11EdgeS000G037082P04LogH4 q11EdgeS000G037082P04LogH3 q11EdgeS000G037082P04LogH4_exact hBridge32
theorem q11EdgeS000G037082P04LogH2_exact : hsum (q11EdgeS000G037082P04LogY ^ 2) 2 4 = q11EdgeS000G037082P04LogH2 := by
  have hBridge1 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt2 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge6 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge8 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P04LogH2 = N3.frac (355151632842060280427033123340611984048606534226212694827697363982179727712) (1731414308274802692078612985693948418936609135752968959897992984479769984185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P04LogH3 = N3.frac (14810114049015609254460412404116487966890841786175) (100856386425136043432406133074622387893779468416293) := rfl
  have hInt19 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100856386425136043432406133074622387893779468416293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346282861654960538415722597138789683787321827150593791979598596895953996837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119766413111305199635201 : Int) * (14810114049015609254460412404116487966890841786175 : Int) * (346282861654960538415722597138789683787321827150593791979598596895953996837 : Int) = (1773754237419948402262105240364460052256941415123780569619753417245146175 : Int) * 3433425228971497364081409 * 100856386425136043432406133074622387893779468416293 := rfl
  have hBridge23 : ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH3) = N3.frac (1773754237419948402262105240364460052256941415123780569619753417245146175) (346282861654960538415722597138789683787321827150593791979598596895953996837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (346282861654960538415722597138789683787321827150593791979598596895953996837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1731414308274802692078612985693948418936609135752968959897992984479769984185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 346282861654960538415722597138789683787321827150593791979598596895953996837 + (1773754237419948402262105240364460052256941415123780569619753417245146175 : Int) * 5) * (1731414308274802692078612985693948418936609135752968959897992984479769984185 : Int) = (355151632842060280427033123340611984048606534226212694827697363982179727712 : Int) * 5 * 346282861654960538415722597138789683787321827150593791979598596895953996837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH3)) = N3.frac (355151632842060280427033123340611984048606534226212694827697363982179727712) (1731414308274802692078612985693948418936609135752968959897992984479769984185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1731414308274802692078612985693948418936609135752968959897992984479769984185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1731414308274802692078612985693948418936609135752968959897992984479769984185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355151632842060280427033123340611984048606534226212694827697363982179727712 : Int) * 1731414308274802692078612985693948418936609135752968959897992984479769984185 = (355151632842060280427033123340611984048606534226212694827697363982179727712 : Int) * 1731414308274802692078612985693948418936609135752968959897992984479769984185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH3)) = q11EdgeS000G037082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 2 3 q11EdgeS000G037082P04LogH3 q11EdgeS000G037082P04LogH2 q11EdgeS000G037082P04LogH3_exact hBridge32
theorem q11EdgeS000G037082P04LogH1_exact : hsum (q11EdgeS000G037082P04LogY ^ 2) 1 5 = q11EdgeS000G037082P04LogH1 := by
  have hBridge1 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt2 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge6 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge8 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P04LogH1 = N3.frac (2024095759787097164153050491072802999263176765488284443257060577937212071922064804406782114237895667) (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P04LogH2 = N3.frac (355151632842060280427033123340611984048606534226212694827697363982179727712) (1731414308274802692078612985693948418936609135752968959897992984479769984185) := rfl
  have hInt19 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1731414308274802692078612985693948418936609135752968959897992984479769984185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119766413111305199635201 : Int) * (355151632842060280427033123340611984048606534226212694827697363982179727712 : Int) * (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 : Int) = (42535237176116778710772992830527933514865050898030273878984800494848717686443077401594519910390112 : Int) * 3433425228971497364081409 * 1731414308274802692078612985693948418936609135752968959897992984479769984185 := rfl
  have hBridge23 : ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH2) = N3.frac (42535237176116778710772992830527933514865050898030273878984800494848717686443077401594519910390112) (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 + (42535237176116778710772992830527933514865050898030273878984800494848717686443077401594519910390112 : Int) * 3) * (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 : Int) = (2024095759787097164153050491072802999263176765488284443257060577937212071922064804406782114237895667 : Int) * 3 * 5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH2)) = N3.frac (2024095759787097164153050491072802999263176765488284443257060577937212071922064804406782114237895667) (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2024095759787097164153050491072802999263176765488284443257060577937212071922064804406782114237895667 : Int) * 5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 = (2024095759787097164153050491072802999263176765488284443257060577937212071922064804406782114237895667 : Int) * 5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH2)) = q11EdgeS000G037082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 1 4 q11EdgeS000G037082P04LogH2 q11EdgeS000G037082P04LogH1 q11EdgeS000G037082P04LogH2_exact hBridge32
theorem q11EdgeS000G037082P04LogH0_exact : hsum (q11EdgeS000G037082P04LogY ^ 2) 0 6 = q11EdgeS000G037082P04LogH0 := by
  have hBridge1 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt2 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge6 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge8 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P04LogH0 = N3.frac (20653038362142958582682028346744193192469382314109988013713800214224137317181160428415479890222156513410454156036093057755052) (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P04LogH1 = N3.frac (2024095759787097164153050491072802999263176765488284443257060577937212071922064804406782114237895667) (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665) := rfl
  have hInt19 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119766413111305199635201 : Int) * (2024095759787097164153050491072802999263176765488284443257060577937212071922064804406782114237895667 : Int) * (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 : Int) = (242418688943502653656949738524592994210480210488194302482419159083501931498088252514129667537189438703714587302698298574067 : Int) * 3433425228971497364081409 * 5944681567832941156326832494726825197244935143770762508134227332327090062706865181015562782982516665 := rfl
  have hBridge23 : ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH1) = N3.frac (242418688943502653656949738524592994210480210488194302482419159083501931498088252514129667537189438703714587302698298574067) (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 + (242418688943502653656949738524592994210480210488194302482419159083501931498088252514129667537189438703714587302698298574067 : Int) * 1) * (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 : Int) = (20653038362142958582682028346744193192469382314109988013713800214224137317181160428415479890222156513410454156036093057755052 : Int) * 1 * 20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH1)) = N3.frac (20653038362142958582682028346744193192469382314109988013713800214224137317181160428415479890222156513410454156036093057755052) (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20653038362142958582682028346744193192469382314109988013713800214224137317181160428415479890222156513410454156036093057755052 : Int) * 20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 = (20653038362142958582682028346744193192469382314109988013713800214224137317181160428415479890222156513410454156036093057755052 : Int) * 20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P04LogY ^ 2) * q11EdgeS000G037082P04LogH1)) = q11EdgeS000G037082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 0 5 q11EdgeS000G037082P04LogH1 q11EdgeS000G037082P04LogH0 q11EdgeS000G037082P04LogH1_exact hBridge32
theorem q11EdgeS000G037082P04LogP0_exact : (q11EdgeS000G037082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P04LogP0 := by
  have hBridge1 : q11EdgeS000G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082P04LogP1_exact : (q11EdgeS000G037082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P04LogP1 := by
  have hBridge1 : q11EdgeS000G037082P04LogP1 = N3.frac (119766413111305199635201) (3433425228971497364081409) := rfl
  have hBridge2 : q11EdgeS000G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt4 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge8 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge10 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119766413111305199635201 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1 * 3433425228971497364081409 := rfl
  have hBridge15 : (q11EdgeS000G037082P04LogP0 * (q11EdgeS000G037082P04LogY ^ 2)) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119766413111305199635201 : Int) * 3433425228971497364081409 = (119766413111305199635201 : Int) * 3433425228971497364081409 := rfl
  have hBridge19 : (q11EdgeS000G037082P04LogP0 * (q11EdgeS000G037082P04LogY ^ 2)) = q11EdgeS000G037082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 0 q11EdgeS000G037082P04LogP0 q11EdgeS000G037082P04LogP1 q11EdgeS000G037082P04LogP0_exact hBridge19
theorem q11EdgeS000G037082P04LogP2_exact : (q11EdgeS000G037082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P04LogP2 := by
  have hBridge1 : q11EdgeS000G037082P04LogP2 = N3.frac (14343993709547818029502712073857948823478310401) (11788408802937979102489028541189629753818379425281) := rfl
  have hBridge2 : q11EdgeS000G037082P04LogP1 = N3.frac (119766413111305199635201) (3433425228971497364081409) := rfl
  have hBridge3 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt4 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge8 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge10 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge9.trans hBridge8
  have hInt11 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11788408802937979102489028541189629753818379425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119766413111305199635201 : Int) * (119766413111305199635201 : Int) * (11788408802937979102489028541189629753818379425281 : Int) = (14343993709547818029502712073857948823478310401 : Int) * 3433425228971497364081409 * 3433425228971497364081409 := rfl
  have hBridge15 : (q11EdgeS000G037082P04LogP1 * (q11EdgeS000G037082P04LogY ^ 2)) = N3.frac (14343993709547818029502712073857948823478310401) (11788408802937979102489028541189629753818379425281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11788408802937979102489028541189629753818379425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11788408802937979102489028541189629753818379425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14343993709547818029502712073857948823478310401 : Int) * 11788408802937979102489028541189629753818379425281 = (14343993709547818029502712073857948823478310401 : Int) * 11788408802937979102489028541189629753818379425281 := rfl
  have hBridge19 : (q11EdgeS000G037082P04LogP1 * (q11EdgeS000G037082P04LogY ^ 2)) = q11EdgeS000G037082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 1 q11EdgeS000G037082P04LogP1 q11EdgeS000G037082P04LogP2 q11EdgeS000G037082P04LogP1_exact hBridge19
theorem q11EdgeS000G037082P04LogP3_exact : (q11EdgeS000G037082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P04LogP3 := by
  have hBridge1 : q11EdgeS000G037082P04LogP3 = N3.frac (1717928676283667100777555232945828400704181323584073774989321044025601) (40474620193436946048590952912326066936180473303316157504108926909916700929) := rfl
  have hBridge2 : q11EdgeS000G037082P04LogP2 = N3.frac (14343993709547818029502712073857948823478310401) (11788408802937979102489028541189629753818379425281) := rfl
  have hBridge3 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt4 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge8 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge10 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge9.trans hBridge8
  have hInt11 : (11788408802937979102489028541189629753818379425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40474620193436946048590952912326066936180473303316157504108926909916700929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14343993709547818029502712073857948823478310401 : Int) * (119766413111305199635201 : Int) * (40474620193436946048590952912326066936180473303316157504108926909916700929 : Int) = (1717928676283667100777555232945828400704181323584073774989321044025601 : Int) * 11788408802937979102489028541189629753818379425281 * 3433425228971497364081409 := rfl
  have hBridge15 : (q11EdgeS000G037082P04LogP2 * (q11EdgeS000G037082P04LogY ^ 2)) = N3.frac (1717928676283667100777555232945828400704181323584073774989321044025601) (40474620193436946048590952912326066936180473303316157504108926909916700929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40474620193436946048590952912326066936180473303316157504108926909916700929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40474620193436946048590952912326066936180473303316157504108926909916700929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1717928676283667100777555232945828400704181323584073774989321044025601 : Int) * 40474620193436946048590952912326066936180473303316157504108926909916700929 = (1717928676283667100777555232945828400704181323584073774989321044025601 : Int) * 40474620193436946048590952912326066936180473303316157504108926909916700929 := rfl
  have hBridge19 : (q11EdgeS000G037082P04LogP2 * (q11EdgeS000G037082P04LogY ^ 2)) = q11EdgeS000G037082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 2 q11EdgeS000G037082P04LogP2 q11EdgeS000G037082P04LogP3 q11EdgeS000G037082P04LogP2_exact hBridge19
theorem q11EdgeS000G037082P04LogP4_exact : (q11EdgeS000G037082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P04LogP4 := by
  have hBridge1 : q11EdgeS000G037082P04LogP4 = N3.frac (205750155539547373419027461365161756883397119109910608267145500426156159566361996885704780801) (138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961) := rfl
  have hBridge2 : q11EdgeS000G037082P04LogP3 = N3.frac (1717928676283667100777555232945828400704181323584073774989321044025601) (40474620193436946048590952912326066936180473303316157504108926909916700929) := rfl
  have hBridge3 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt4 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge8 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge10 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge9.trans hBridge8
  have hInt11 : (40474620193436946048590952912326066936180473303316157504108926909916700929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1717928676283667100777555232945828400704181323584073774989321044025601 : Int) * (119766413111305199635201 : Int) * (138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961 : Int) = (205750155539547373419027461365161756883397119109910608267145500426156159566361996885704780801 : Int) * 40474620193436946048590952912326066936180473303316157504108926909916700929 * 3433425228971497364081409 := rfl
  have hBridge15 : (q11EdgeS000G037082P04LogP3 * (q11EdgeS000G037082P04LogY ^ 2)) = N3.frac (205750155539547373419027461365161756883397119109910608267145500426156159566361996885704780801) (138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205750155539547373419027461365161756883397119109910608267145500426156159566361996885704780801 : Int) * 138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961 = (205750155539547373419027461365161756883397119109910608267145500426156159566361996885704780801 : Int) * 138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961 := rfl
  have hBridge19 : (q11EdgeS000G037082P04LogP3 * (q11EdgeS000G037082P04LogY ^ 2)) = q11EdgeS000G037082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 3 q11EdgeS000G037082P04LogP3 q11EdgeS000G037082P04LogP4 q11EdgeS000G037082P04LogP3_exact hBridge19
theorem q11EdgeS000G037082P04LogP5_exact : (q11EdgeS000G037082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P04LogP5 := by
  have hBridge1 : q11EdgeS000G037082P04LogP5 = N3.frac (24641958126064730695271442313409699903556335714035995575450198916250697977905796988322527055600494479103246868576001) (477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049) := rfl
  have hBridge2 : q11EdgeS000G037082P04LogP4 = N3.frac (205750155539547373419027461365161756883397119109910608267145500426156159566361996885704780801) (138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961) := rfl
  have hBridge3 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt4 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge8 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge10 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge9.trans hBridge8
  have hInt11 : (138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205750155539547373419027461365161756883397119109910608267145500426156159566361996885704780801 : Int) * (119766413111305199635201 : Int) * (477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049 : Int) = (24641958126064730695271442313409699903556335714035995575450198916250697977905796988322527055600494479103246868576001 : Int) * 138966582105185637420627253123484225390141341023212630060280638937516391076264380854909259861928961 * 3433425228971497364081409 := rfl
  have hBridge15 : (q11EdgeS000G037082P04LogP4 * (q11EdgeS000G037082P04LogY ^ 2)) = N3.frac (24641958126064730695271442313409699903556335714035995575450198916250697977905796988322527055600494479103246868576001) (477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24641958126064730695271442313409699903556335714035995575450198916250697977905796988322527055600494479103246868576001 : Int) * 477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049 = (24641958126064730695271442313409699903556335714035995575450198916250697977905796988322527055600494479103246868576001 : Int) * 477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049 := rfl
  have hBridge19 : (q11EdgeS000G037082P04LogP4 * (q11EdgeS000G037082P04LogY ^ 2)) = q11EdgeS000G037082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 4 q11EdgeS000G037082P04LogP4 q11EdgeS000G037082P04LogP5 q11EdgeS000G037082P04LogP4_exact hBridge19
theorem q11EdgeS000G037082P04LogP6_exact : (q11EdgeS000G037082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P04LogP6 := by
  have hBridge1 : q11EdgeS000G037082P04LogP6 = N3.frac (2951278936797752669807555087766540804933590717109658485756012766915815836044540631318653895847302487674453944842307985528253152095543411201) (1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041) := rfl
  have hBridge2 : q11EdgeS000G037082P04LogP5 = N3.frac (24641958126064730695271442313409699903556335714035995575450198916250697977905796988322527055600494479103246868576001) (477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049) := rfl
  have hBridge3 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hInt4 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge8 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge10 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge9.trans hBridge8
  have hInt11 : (477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24641958126064730695271442313409699903556335714035995575450198916250697977905796988322527055600494479103246868576001 : Int) * (119766413111305199635201 : Int) * (1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041 : Int) = (2951278936797752669807555087766540804933590717109658485756012766915815836044540631318653895847302487674453944842307985528253152095543411201 : Int) * 477131368983883385353833006425912731907350958266483489353460855834456411613370518397693901309518710837300405502858578786049 * 3433425228971497364081409 := rfl
  have hBridge15 : (q11EdgeS000G037082P04LogP5 * (q11EdgeS000G037082P04LogY ^ 2)) = N3.frac (2951278936797752669807555087766540804933590717109658485756012766915815836044540631318653895847302487674453944842307985528253152095543411201) (1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2951278936797752669807555087766540804933590717109658485756012766915815836044540631318653895847302487674453944842307985528253152095543411201 : Int) * 1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041 = (2951278936797752669807555087766540804933590717109658485756012766915815836044540631318653895847302487674453944842307985528253152095543411201 : Int) * 1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041 := rfl
  have hBridge19 : (q11EdgeS000G037082P04LogP5 * (q11EdgeS000G037082P04LogY ^ 2)) = q11EdgeS000G037082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04LogY ^ 2) 5 q11EdgeS000G037082P04LogP5 q11EdgeS000G037082P04LogP6 q11EdgeS000G037082P04LogP5_exact hBridge19
def q11EdgeS000G037082P04LogPositive : QI := ⟨((1108660386685 : Rat) / 1099511627776), ((1108660388221 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P04LogPositive_exact : logPos q11EdgeS000G037082P04LogArgument q11EdgeS000G037082P04LogK = q11EdgeS000G037082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082P04LogArgument q11EdgeS000G037082P04LogK q11EdgeS000G037082P04LogDown q11EdgeS000G037082P04LogUp q11EdgeS000G037082P04LogY q11EdgeS000G037082P04LogH0 q11EdgeS000G037082P04LogP6 q11EdgeS000G037082P04LogPositive
    q11EdgeS000G037082P04LogDown_exact q11EdgeS000G037082P04LogUp_exact q11EdgeS000G037082P04LogY_exact q11EdgeS000G037082P04LogH0_exact q11EdgeS000G037082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P04LogDown = N3.frac (753438784127) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082P04LogUp = N3.frac (5886240501) (8589934592) := rfl
  have hBridge6 : q11EdgeS000G037082P04LogY = N3.frac (-346072843649) (1852950411903) := rfl
  have hBridge7 : q11EdgeS000G037082P04LogH0 = N3.frac (20653038362142958582682028346744193192469382314109988013713800214224137317181160428415479890222156513410454156036093057755052) (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985) := rfl
  have hBridge8 : q11EdgeS000G037082P04LogP6 = N3.frac (2951278936797752669807555087766540804933590717109658485756012766915815836044540631318653895847302487674453944842307985528253152095543411201) (1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753438784127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753438784126 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852950411903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852950411902 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346072843649 : Int) * 1 < (0 : Int) * 1852950411903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346072843648 rfl
  have hBridge16 : q11EdgeS000G037082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082P04LogY) = N3.frac (346072843649) (1852950411903) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346072843649) (1852950411903))
  have hInt18 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346072843649 : Int) * (20653038362142958582682028346744193192469382314109988013713800214224137317181160428415479890222156513410454156036093057755052 : Int) * (37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 : Int) = (-7147455715978699146170800235124989128896106709810591688459240049370812579610742054351416228860156054941103072903961082377278437735864748 : Int) * 1852950411903 * 20410619673199455929025078608219600198258902103621793711231381055140635385683072175901350222684967074706739568733394759180985 := rfl
  have hBridge22 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0) = N3.frac (-7147455715978699146170800235124989128896106709810591688459240049370812579610742054351416228860156054941103072903961082377278437735864748) (37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7147455715978699146170800235124989128896106709810591688459240049370812579610742054351416228860156054941103072903961082377278437735864748 : Int) * (37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 : Int) = (-14294911431957398292341600470249978257792213419621183376918480098741625159221484108702832457720312109882206145807922164754556875471729496 : Int) * 1 * 37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) = N3.frac (-14294911431957398292341600470249978257792213419621183376918480098741625159221484108702832457720312109882206145807922164754556875471729496) (37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3035493877308305892966580379596266384402209175143167754049803418777198801724453425587139348319022913399114546961537594296536894333773583447359937477382464977023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346072843649 : Int) * (2951278936797752669807555087766540804933590717109658485756012766915815836044540631318653895847302487674453944842307985528253152095543411201 : Int) * (3035493877308305892966580379596266384402209175143167754049803418777198801724453425587139348319022913399114546961537594296536894333773583447359937477382464977023 : Int) = (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449 : Int) * 1852950411903 * 1638194879802973807972292805734068822214338810324276836962250165150419075404832839045996085569549787660135654166966856072958243511187137515229463041 := rfl
  have hBridge32 : ((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) = N3.frac (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449) (3035493877308305892966580379596266384402209175143167754049803418777198801724453425587139348319022913399114546961537594296536894333773583447359937477382464977023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852950411903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346072843649 : Int) * (-346072843649 : Int) * (3433425228971497364081409 : Int) = (119766413111305199635201 : Int) * 1852950411903 * 1852950411903 := rfl
  have hBridge37 : (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) = N3.frac (119766413111305199635201) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082P04LogY ^ 2) = (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogY) := pow_two q11EdgeS000G037082P04LogY
  have hBridge39 : (q11EdgeS000G037082P04LogY ^ 2) = N3.frac (119766413111305199635201) (3433425228971497364081409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3433425228971497364081409 - (119766413111305199635201 : Int) * 1) * (3433425228971497364081409 : Int) = (3313658815860192164446208 : Int) * 1 * 3433425228971497364081409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2)) = N3.frac (3313658815860192164446208) (3433425228971497364081409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3035493877308305892966580379596266384402209175143167754049803418777198801724453425587139348319022913399114546961537594296536894333773583447359937477382464977023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3433425228971497364081409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2929608299652826341534198099766918776959868171884586254150509816577487286316401644292752184873314694630227527971333283146654624246466746880215030465552371941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3313658815860192164446208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449 : Int) * 3433425228971497364081409 * (2929608299652826341534198099766918776959868171884586254150509816577487286316401644292752184873314694630227527971333283146654624246466746880215030465552371941376 : Int) = (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449 : Int) * 3035493877308305892966580379596266384402209175143167754049803418777198801724453425587139348319022913399114546961537594296536894333773583447359937477382464977023 * (3313658815860192164446208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))) = N3.frac (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449) (2929608299652826341534198099766918776959868171884586254150509816577487286316401644292752184873314694630227527971333283146654624246466746880215030465552371941376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2929608299652826341534198099766918776959868171884586254150509816577487286316401644292752184873314694630227527971333283146654624246466746880215030465552371941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1464804149826413170767099049883459388479934085942293127075254908288743643158200822146376092436657347315113763985666641573327312123233373440107515232776185970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449 : Int) * (1464804149826413170767099049883459388479934085942293127075254908288743643158200822146376092436657347315113763985666641573327312123233373440107515232776185970688 : Int) = (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449 : Int) * 1 * 2929608299652826341534198099766918776959868171884586254150509816577487286316401644292752184873314694630227527971333283146654624246466746880215030465552371941376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2)))) = N3.frac (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449) (1464804149826413170767099049883459388479934085942293127075254908288743643158200822146376092436657347315113763985666641573327312123233373440107515232776185970688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G037082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G037082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G037082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((5886240501 : Int) * 1099511627776 - (753438784127 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G037082P04LogUp - q11EdgeS000G037082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753438784127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753438784127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753438784127 : Int) = (1 : Int) * 1099511627776 * (753438784127 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082P04LogUp - q11EdgeS000G037082P04LogDown) / q11EdgeS000G037082P04LogDown) = N3.frac (1) (753438784127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1464804149826413170767099049883459388479934085942293127075254908288743643158200822146376092436657347315113763985666641573327312123233373440107515232776185970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14294911431957398292341600470249978257792213419621183376918480098741625159221484108702832457720312109882206145807922164754556875471729496 : Int) * 1464804149826413170767099049883459388479934085942293127075254908288743643158200822146376092436657347315113763985666641573327312123233373440107515232776185970688 - (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449 : Int) * 37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455) * (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 : Int) = (-213158067191230878837690168688278961792937930939241082166601275593271922394054552653523361147992105642147331151706159442423277319270881902851341803136593185573121 : Int) * 37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 * 1464804149826413170767099049883459388479934085942293127075254908288743643158200822146376092436657347315113763985666641573327312123233373440107515232776185970688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))))) = N3.frac (-213158067191230878837690168688278961792937930939241082166601275593271922394054552653523361147992105642147331151706159442423277319270881902851341803136593185573121) (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-213158067191230878837690168688278961792937930939241082166601275593271922394054552653523361147992105642147331151706159442423277319270881902851341803136593185573121 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880) * (53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 : Int) = (54229934695508702736243791092363192977138793966722088037531166166116425451389805298751186471161816189378451227987848042032100976600857317412045077643455038765268813294567157967 : Int) * 563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))))) + ((q11EdgeS000G037082P04LogK : Rat) * L2.lo)) = N3.frac (54229934695508702736243791092363192977138793966722088037531166166116425451389805298751186471161816189378451227987848042032100976600857317412045077643455038765268813294567157967) (53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1464804149826413170767099049883459388479934085942293127075254908288743643158200822146376092436657347315113763985666641573327312123233373440107515232776185970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14294911431957398292341600470249978257792213419621183376918480098741625159221484108702832457720312109882206145807922164754556875471729496 : Int) * 1464804149826413170767099049883459388479934085942293127075254908288743643158200822146376092436657347315113763985666641573327312123233373440107515232776185970688 + (1021357494058995612432882334807584548599361148070448630328826699846505013772720528502368262394708244195370049664863321436023307777252411654255788312449 : Int) * 37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455) * (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 : Int) = (-213158066404785608412263547114959563991097828517732998152355830240075363512245692048528554201168543598221983121271221200478519813532934914366984829359636184987391 : Int) * 37819866130650407113562514940317462148841813116342555845353882563462391093494585857350885365417970515683846056814692399015907646675264455 * 1464804149826413170767099049883459388479934085942293127075254908288743643158200822146376092436657347315113763985666641573327312123233373440107515232776185970688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))))) = N3.frac (-213158066404785608412263547114959563991097828517732998152355830240075363512245692048528554201168543598221983121271221200478519813532934914366984829359636184987391) (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753438784127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-213158066404785608412263547114959563991097828517732998152355830240075363512245692048528554201168543598221983121271221200478519813532934914366984829359636184987391 : Int) * 753438784127 + (1 : Int) * 563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880) * (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 : Int) = (-213158066404037107525975073998361020202307262616378532235167572404862749351651638657960777780563884109162124313145786645595622428022710042258932730442574361949951 : Int) * 563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 * 753438784127 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))))) + ((q11EdgeS000G037082P04LogUp - q11EdgeS000G037082P04LogDown) / q11EdgeS000G037082P04LogDown)) = N3.frac (-213158066404037107525975073998361020202307262616378532235167572404862749351651638657960777780563884109162124313145786645595622428022710042258932730442574361949951) (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-213158066404037107525975073998361020202307262616378532235167572404862749351651638657960777780563884109162124313145786645595622428022710042258932730442574361949951 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880) * (53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 : Int) = (54229934770581350909847134472841506397636815530373441269014935815105601128713228710592094137621856869885912435352559703777200281707700805590667428625063288541351117937171762993 : Int) * 563949597683169070745333134205131864564774623087782853923973139691166302615907316526354795588113078716318799134481657005731015167444848774441393364618831598714880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))))) + ((q11EdgeS000G037082P04LogUp - q11EdgeS000G037082P04LogDown) / q11EdgeS000G037082P04LogDown)) + ((q11EdgeS000G037082P04LogK : Rat) * L2.hi)) = N3.frac (54229934770581350909847134472841506397636815530373441269014935815105601128713228710592094137621856869885912435352559703777200281707700805590667428625063288541351117937171762993) (53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108660386685 : Int) * 53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 ≤ (54229934695508702736243791092363192977138793966722088037531166166116425451389805298751186471161816189378451227987848042032100976600857317412045077643455038765268813294567157967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47404550104836083737560536042812368872473896195117222727041540624739081559949592466459322884013985955834759053886956800012580956099576437578159910997732799717365233646296891392 rfl
  have hInt115 : (54229934695508702736243791092363192977138793966722088037531166166116425451389805298751186471161816189378451227987848042032100976600857317412045077643455038765268813294567157967 : Int) * 1099511627776 < ((1108660386685 : Int)+1) * 53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6377874600971513493859326151738323167471193439566658453146937815656874728951480658078602415450533422476283649215313040774449756738105215868170480372929088282634766353703108607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))))) + ((q11EdgeS000G037082P04LogK : Rat) * L2.lo))) = N3.frac (1108660386685) 1099511627776 := root129_rdn_cert (1108660386685 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108660388221 : Int)-1) * 53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 < (54229934770581350909847134472841506397636815530373441269014935815105601128713228710592094137621856869885912435352559703777200281707700805590667428625063288541351117937171762993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34632221503739849133656957846386141594609492649236909622439836595250784462866367395540996489914166071132608298146796940712390034801112970425087306682377009457076426137107693567 rfl
  have hInt119 : (54229934770581350909847134472841506397636815530373441269014935815105601128713228710592094137621856869885912435352559703777200281707700805590667428625063288541351117937171762993 : Int) * 1099511627776 ≤ (1108660388221 : Int) * 53782424705807597231419862194550692039945089634683881180188478440395956288901073124537925299464519378311042703102269840787030712837681653446330391370661888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19150203202067748097762904348164550445335596985446971557748641845145171826034705728996928809550353307178434404955472900074640678036568683021243084688284878542923573862892306432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))))) + ((q11EdgeS000G037082P04LogUp - q11EdgeS000G037082P04LogDown) / q11EdgeS000G037082P04LogDown)) + ((q11EdgeS000G037082P04LogK : Rat) * L2.hi))) = N3.frac (1108660388221) 1099511627776 := root129_rup_cert (1108660388221 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082P04LogPositive.lo = N3.frac (1108660386685) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G037082P04LogPositive.hi = N3.frac (1108660388221) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108660386685 : Int) * 1099511627776 = (1108660386685 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))))) + ((q11EdgeS000G037082P04LogK : Rat) * L2.lo))) = q11EdgeS000G037082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108660388221 : Int) * 1099511627776 = (1108660388221 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082P04LogY * q11EdgeS000G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P04LogY) * q11EdgeS000G037082P04LogP6) / ((1 : Rat) - (q11EdgeS000G037082P04LogY ^ 2))))) + ((q11EdgeS000G037082P04LogUp - q11EdgeS000G037082P04LogDown) / q11EdgeS000G037082P04LogDown)) + ((q11EdgeS000G037082P04LogK : Rat) * L2.hi))) = q11EdgeS000G037082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082P04LogValue : QI := ⟨((1108660386685 : Rat) / 1099511627776), ((1108660388221 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P04LogValue_exact : logI q11EdgeS000G037082P04LogArgument = q11EdgeS000G037082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082P04LogArgument q11EdgeS000G037082P04LogK q11EdgeS000G037082P04LogPositive q11EdgeS000G037082P04LogValue q11EdgeS000G037082P04LogK_exact q11EdgeS000G037082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P04LogArgument = N3.frac (4289896473539640949473206882680640933193161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (4289896473539640949473206882680640933193161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4289896473539640949473206882680640933193160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P04LogPositive.lo = N3.frac (1108660386685) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082P04LogPositive.hi = N3.frac (1108660388221) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082P04LogValue.lo = N3.frac (1108660386685) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082P04LogValue.hi = N3.frac (1108660388221) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1108660386685 : Int) * 1099511627776 = (1108660386685 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082P04LogPositive.lo = q11EdgeS000G037082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108660388221 : Int) * 1099511627776 = (1108660388221 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082P04LogPositive.hi = q11EdgeS000G037082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082P04AtanMagnitude : Rat := ((2069568611267999348131 : Rat) / 82354336825000000000)
def q11EdgeS000G037082P04AtanReduced : Rat := ((82354336825000000000 : Rat) / 2069568611267999348131)
def q11EdgeS000G037082P04AtanRatio : Rat := ((82354336825000000000 : Rat) / 2069568611267999348131)
def q11EdgeS000G037082P04AtanDown : Rat := ((43752862525 : Rat) / 1099511627776)
def q11EdgeS000G037082P04AtanUp : Rat := ((21876431263 : Rat) / 549755813888)
def q11EdgeS000G037082P04AtanIndex : Nat := 0
theorem q11EdgeS000G037082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082P04AtanArgument = q11EdgeS000G037082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082P04AtanArgument = N3.frac (2069568611267999348131) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (2069568611267999348131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069568611267999348131 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082P04AtanMagnitude = N3.frac (2069568611267999348131) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069568611267999348131 : Int) * 82354336825000000000 = (2069568611267999348131 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082P04AtanArgument = q11EdgeS000G037082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082P04AtanMagnitude = q11EdgeS000G037082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G037082P04AtanMagnitude = N3.frac (2069568611267999348131) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (2069568611267999348131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1987214274442999348130 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (2069568611267999348131 : Int) = (82354336825000000000 : Int) * 1 * (2069568611267999348131 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082P04AtanMagnitude) = N3.frac (82354336825000000000) (2069568611267999348131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082P04AtanReduced = N3.frac (82354336825000000000) (2069568611267999348131) := rfl
  have hInt14 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 2069568611267999348131 = (82354336825000000000 : Int) * 2069568611267999348131 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082P04AtanMagnitude) = q11EdgeS000G037082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082P04AtanIndex_exact : atIdx q11EdgeS000G037082P04AtanReduced = q11EdgeS000G037082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G037082P04AtanReduced = N3.frac (82354336825000000000) (2069568611267999348131) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2069568611267999348131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2069568611267999348130 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 2069568611267999348131 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1410733916667999348130 rfl
  have hBridge13 : q11EdgeS000G037082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082P04AtanIndex]
theorem q11EdgeS000G037082P04AtanRatio_exact : (q11EdgeS000G037082P04AtanReduced - (q11EdgeS000G037082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082P04AtanReduced * ((q11EdgeS000G037082P04AtanIndex : Rat) / 4)) = q11EdgeS000G037082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G037082P04AtanReduced = N3.frac (82354336825000000000) (2069568611267999348131) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 2069568611267999348131) * (2069568611267999348131 : Int) = (82354336825000000000 : Int) * 2069568611267999348131 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082P04AtanReduced - ((q11EdgeS000G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (2069568611267999348131) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2069568611267999348131 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082P04AtanReduced * ((q11EdgeS000G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082P04AtanReduced * ((q11EdgeS000G037082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (2069568611267999348131 : Int) = (82354336825000000000 : Int) * 2069568611267999348131 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P04AtanReduced - ((q11EdgeS000G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P04AtanReduced * ((q11EdgeS000G037082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (2069568611267999348131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082P04AtanRatio = N3.frac (82354336825000000000) (2069568611267999348131) := rfl
  have hInt35 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2069568611267999348131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 2069568611267999348131 = (82354336825000000000 : Int) * 2069568611267999348131 := rfl
  have hBridge38 : ((q11EdgeS000G037082P04AtanReduced - ((q11EdgeS000G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P04AtanReduced * ((q11EdgeS000G037082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082P04AtanDown_exact : rdn q11EdgeS000G037082P04AtanRatio = q11EdgeS000G037082P04AtanDown := by
  have hBridge1 : q11EdgeS000G037082P04AtanRatio = N3.frac (82354336825000000000) (2069568611267999348131) := rfl
  have hInt2 : 0 < (2069568611267999348131 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43752862525 : Int) * 2069568611267999348131 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2004788240634741309225 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((43752862525 : Int)+1) * 2069568611267999348131 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64780370633258038905 rfl
  have hBridge5 : (rdn q11EdgeS000G037082P04AtanRatio) = N3.frac (43752862525) 1099511627776 := root129_rdn_cert (43752862525 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43752862525 : Int) * 1099511627776 = (43752862525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082P04AtanRatio) = q11EdgeS000G037082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082P04AtanUp_exact : rup q11EdgeS000G037082P04AtanRatio = q11EdgeS000G037082P04AtanUp := by
  have hBridge1 : q11EdgeS000G037082P04AtanRatio = N3.frac (82354336825000000000) (2069568611267999348131) := rfl
  have hInt2 : 0 < (2069568611267999348131 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43752862526 : Int)-1) * 2069568611267999348131 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2004788240634741309224 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (43752862526 : Int) * 2069568611267999348131 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64780370633258038906 rfl
  have hBridge5 : (rup q11EdgeS000G037082P04AtanRatio) = N3.frac (43752862526) 1099511627776 := root129_rup_cert (43752862526 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P04AtanUp = N3.frac (21876431263) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43752862526 : Int) * 549755813888 = (21876431263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082P04AtanRatio) = q11EdgeS000G037082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082P04AtanH0 : Rat := ((1788555514984503261980838033981965793916288973148850719487039913019625799890786229778660257102148479683452925258255068265193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G037082P04AtanH1 : Rat := ((492944748330802638753572577662756416680745836060259222070486391715563592965890107165348867159862431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G037082P04AtanH2 : Rat := ((1223041822398395288886254410019167870413116361680862097007967563110113632893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G037082P04AtanH3 : Rat := ((144510694761371103532155632998171249109396387893999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G037082P04AtanH4 : Rat := ((13280955198948736977387311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G037082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P04AtanP1 : Rat := ((1914312979131549375625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G037082P04AtanP2 : Rat := ((3664594182071507795293872711977327344140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G037082P04AtanP3 : Rat := ((7015180205989451555201250071285355757268840909949813720947265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G037082P04AtanP4 : Rat := ((13429250519272343225208259205909141406869191037277813721612989605573717651519775390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G037082P04AtanP5 : Rat := ((25707788569052145792680874356474948149046518020444867803030781311685104792088542682405700206851959228515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G037082P04AtanP6 : Rat := ((49212753322506203953687562962761905646545129026256316673950873545693805228678287826136650079146322817878596425116062164306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G037082P04AtanH6_exact : hsum (-q11EdgeS000G037082P04AtanDown ^ 2) 6 0 = q11EdgeS000G037082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge8 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (-1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082P04AtanH5_exact : hsum (-q11EdgeS000G037082P04AtanDown ^ 2) 5 1 = q11EdgeS000G037082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge8 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (-1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1914312979131549375625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH6)) = q11EdgeS000G037082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P04AtanDown ^ 2) 5 0 q11EdgeS000G037082P04AtanH6 q11EdgeS000G037082P04AtanH5 q11EdgeS000G037082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39d0500cf676e36b : q11EdgeS000G037082P04AtanH4 = N3.frac (13280955198948736977387311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanH4_exact : hsum (-q11EdgeS000G037082P04AtanDown ^ 2) 4 2 = q11EdgeS000G037082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge8 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (-1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P04AtanH4 = N3.frac (13280955198948736977387311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39d0500cf676e36b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1914312979131549375625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1914312979131549375625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH5) = N3.frac (-1914312979131549375625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1914312979131549375625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280955198948736977387311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH5)) = N3.frac (13280955198948736977387311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280955198948736977387311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280955198948736977387311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH5)) = q11EdgeS000G037082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P04AtanDown ^ 2) 4 1 q11EdgeS000G037082P04AtanH5 q11EdgeS000G037082P04AtanH4 q11EdgeS000G037082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_72563cc6cba74e22 : q11EdgeS000G037082P04AtanH3 = N3.frac (144510694761371103532155632998171249109396387893999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanH3_exact : hsum (-q11EdgeS000G037082P04AtanDown ^ 2) 3 3 = q11EdgeS000G037082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge8 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (-1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P04AtanH3 = N3.frac (144510694761371103532155632998171249109396387893999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72563cc6cba74e22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P04AtanH4 = N3.frac (13280955198948736977387311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39d0500cf676e36b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1914312979131549375625 : Int) * (13280955198948736977387311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-25423904912612195715595062962967119505847694375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH4) = N3.frac (-25423904912612195715595062962967119505847694375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-25423904912612195715595062962967119505847694375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144510694761371103532155632998171249109396387893999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH4)) = N3.frac (144510694761371103532155632998171249109396387893999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144510694761371103532155632998171249109396387893999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144510694761371103532155632998171249109396387893999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH4)) = q11EdgeS000G037082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P04AtanDown ^ 2) 3 2 q11EdgeS000G037082P04AtanH4 q11EdgeS000G037082P04AtanH3 q11EdgeS000G037082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4de972b47bbb8133 : q11EdgeS000G037082P04AtanH2 = N3.frac (1223041822398395288886254410019167870413116361680862097007967563110113632893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanH2_exact : hsum (-q11EdgeS000G037082P04AtanDown ^ 2) 2 4 = q11EdgeS000G037082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge8 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (-1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P04AtanH2 = N3.frac (1223041822398395288886254410019167870413116361680862097007967563110113632893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4de972b47bbb8133
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P04AtanH3 = N3.frac (144510694761371103532155632998171249109396387893999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72563cc6cba74e22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1914312979131549375625 : Int) * (144510694761371103532155632998171249109396387893999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-276638698605010302994151599134932211065995770788368194061106877134374375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH3) = N3.frac (-276638698605010302994151599134932211065995770788368194061106877134374375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-276638698605010302994151599134932211065995770788368194061106877134374375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223041822398395288886254410019167870413116361680862097007967563110113632893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH3)) = N3.frac (1223041822398395288886254410019167870413116361680862097007967563110113632893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223041822398395288886254410019167870413116361680862097007967563110113632893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223041822398395288886254410019167870413116361680862097007967563110113632893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH3)) = q11EdgeS000G037082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P04AtanDown ^ 2) 2 3 q11EdgeS000G037082P04AtanH3 q11EdgeS000G037082P04AtanH2 q11EdgeS000G037082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_79f8c4daa76753bf : q11EdgeS000G037082P04AtanH1 = N3.frac (492944748330802638753572577662756416680745836060259222070486391715563592965890107165348867159862431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanH1_exact : hsum (-q11EdgeS000G037082P04AtanDown ^ 2) 1 5 = q11EdgeS000G037082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge8 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (-1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P04AtanH1 = N3.frac (492944748330802638753572577662756416680745836060259222070486391715563592965890107165348867159862431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79f8c4daa76753bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P04AtanH2 = N3.frac (1223041822398395288886254410019167870413116361680862097007967563110113632893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4de972b47bbb8133
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1914312979131549375625 : Int) * (1223041822398395288886254410019167870413116361680862097007967563110113632893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-468256966927590279677436462410121792478908604127567787280219691369163689437859889955374922486625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH2) = N3.frac (-468256966927590279677436462410121792478908604127567787280219691369163689437859889955374922486625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-468256966927590279677436462410121792478908604127567787280219691369163689437859889955374922486625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492944748330802638753572577662756416680745836060259222070486391715563592965890107165348867159862431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH2)) = N3.frac (492944748330802638753572577662756416680745836060259222070486391715563592965890107165348867159862431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492944748330802638753572577662756416680745836060259222070486391715563592965890107165348867159862431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492944748330802638753572577662756416680745836060259222070486391715563592965890107165348867159862431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH2)) = q11EdgeS000G037082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P04AtanDown ^ 2) 1 4 q11EdgeS000G037082P04AtanH2 q11EdgeS000G037082P04AtanH1 q11EdgeS000G037082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a46ccaa2b6a2c049 : q11EdgeS000G037082P04AtanH0 = N3.frac (1788555514984503261980838033981965793916288973148850719487039913019625799890786229778660257102148479683452925258255068265193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanH0_exact : hsum (-q11EdgeS000G037082P04AtanDown ^ 2) 0 6 = q11EdgeS000G037082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge8 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (-1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P04AtanH0 = N3.frac (1788555514984503261980838033981965793916288973148850719487039913019625799890786229778660257102148479683452925258255068265193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a46ccaa2b6a2c049
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P04AtanH1 = N3.frac (492944748330802638753572577662756416680745836060259222070486391715563592965890107165348867159862431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79f8c4daa76753bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1914312979131549375625 : Int) * (492944748330802638753572577662756416680745836060259222070486391715563592965890107165348867159862431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-943650529724390650713952216121434994197141281801174904607021063043002166884718099683972720987037501627972918858944644375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH1) = N3.frac (-943650529724390650713952216121434994197141281801174904607021063043002166884718099683972720987037501627972918858944644375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-943650529724390650713952216121434994197141281801174904607021063043002166884718099683972720987037501627972918858944644375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788555514984503261980838033981965793916288973148850719487039913019625799890786229778660257102148479683452925258255068265193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH1)) = N3.frac (1788555514984503261980838033981965793916288973148850719487039913019625799890786229778660257102148479683452925258255068265193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788555514984503261980838033981965793916288973148850719487039913019625799890786229778660257102148479683452925258255068265193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788555514984503261980838033981965793916288973148850719487039913019625799890786229778660257102148479683452925258255068265193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P04AtanDown ^ 2)) * q11EdgeS000G037082P04AtanH1)) = q11EdgeS000G037082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P04AtanDown ^ 2) 0 5 q11EdgeS000G037082P04AtanH1 q11EdgeS000G037082P04AtanH0 q11EdgeS000G037082P04AtanH1_exact hBridge33
theorem q11EdgeS000G037082P04AtanP0_exact : (q11EdgeS000G037082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_597acbd495dc2979 : q11EdgeS000G037082P04AtanP1 = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanP1_exact : (q11EdgeS000G037082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G037082P04AtanP1 = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_597acbd495dc2979
  have hBridge2 : q11EdgeS000G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge10 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1914312979131549375625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P04AtanP0 * (q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1914312979131549375625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1914312979131549375625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P04AtanP0 * (q11EdgeS000G037082P04AtanDown ^ 2)) = q11EdgeS000G037082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04AtanDown ^ 2) 0 q11EdgeS000G037082P04AtanP0 q11EdgeS000G037082P04AtanP1 q11EdgeS000G037082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c33607d5015abe1b : q11EdgeS000G037082P04AtanP2 = N3.frac (3664594182071507795293872711977327344140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanP2_exact : (q11EdgeS000G037082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G037082P04AtanP2 = N3.frac (3664594182071507795293872711977327344140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c33607d5015abe1b
  have hBridge2 : q11EdgeS000G037082P04AtanP1 = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_597acbd495dc2979
  have hBridge3 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge10 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1914312979131549375625 : Int) * (1914312979131549375625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3664594182071507795293872711977327344140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P04AtanP1 * (q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (3664594182071507795293872711977327344140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3664594182071507795293872711977327344140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3664594182071507795293872711977327344140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P04AtanP1 * (q11EdgeS000G037082P04AtanDown ^ 2)) = q11EdgeS000G037082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04AtanDown ^ 2) 1 q11EdgeS000G037082P04AtanP1 q11EdgeS000G037082P04AtanP2 q11EdgeS000G037082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7387bdc96832e797 : q11EdgeS000G037082P04AtanP3 = N3.frac (7015180205989451555201250071285355757268840909949813720947265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanP3_exact : (q11EdgeS000G037082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G037082P04AtanP3 = N3.frac (7015180205989451555201250071285355757268840909949813720947265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7387bdc96832e797
  have hBridge2 : q11EdgeS000G037082P04AtanP2 = N3.frac (3664594182071507795293872711977327344140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c33607d5015abe1b
  have hBridge3 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge10 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3664594182071507795293872711977327344140625 : Int) * (1914312979131549375625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7015180205989451555201250071285355757268840909949813720947265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P04AtanP2 * (q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (7015180205989451555201250071285355757268840909949813720947265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7015180205989451555201250071285355757268840909949813720947265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7015180205989451555201250071285355757268840909949813720947265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P04AtanP2 * (q11EdgeS000G037082P04AtanDown ^ 2)) = q11EdgeS000G037082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04AtanDown ^ 2) 2 q11EdgeS000G037082P04AtanP2 q11EdgeS000G037082P04AtanP3 q11EdgeS000G037082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9ca27ece3f068d22 : q11EdgeS000G037082P04AtanP4 = N3.frac (13429250519272343225208259205909141406869191037277813721612989605573717651519775390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanP4_exact : (q11EdgeS000G037082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G037082P04AtanP4 = N3.frac (13429250519272343225208259205909141406869191037277813721612989605573717651519775390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ca27ece3f068d22
  have hBridge2 : q11EdgeS000G037082P04AtanP3 = N3.frac (7015180205989451555201250071285355757268840909949813720947265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7387bdc96832e797
  have hBridge3 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge10 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7015180205989451555201250071285355757268840909949813720947265625 : Int) * (1914312979131549375625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13429250519272343225208259205909141406869191037277813721612989605573717651519775390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P04AtanP3 * (q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (13429250519272343225208259205909141406869191037277813721612989605573717651519775390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13429250519272343225208259205909141406869191037277813721612989605573717651519775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13429250519272343225208259205909141406869191037277813721612989605573717651519775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P04AtanP3 * (q11EdgeS000G037082P04AtanDown ^ 2)) = q11EdgeS000G037082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04AtanDown ^ 2) 3 q11EdgeS000G037082P04AtanP3 q11EdgeS000G037082P04AtanP4 q11EdgeS000G037082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c563cb123af1693a : q11EdgeS000G037082P04AtanP5 = N3.frac (25707788569052145792680874356474948149046518020444867803030781311685104792088542682405700206851959228515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanP5_exact : (q11EdgeS000G037082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G037082P04AtanP5 = N3.frac (25707788569052145792680874356474948149046518020444867803030781311685104792088542682405700206851959228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c563cb123af1693a
  have hBridge2 : q11EdgeS000G037082P04AtanP4 = N3.frac (13429250519272343225208259205909141406869191037277813721612989605573717651519775390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ca27ece3f068d22
  have hBridge3 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge10 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13429250519272343225208259205909141406869191037277813721612989605573717651519775390625 : Int) * (1914312979131549375625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25707788569052145792680874356474948149046518020444867803030781311685104792088542682405700206851959228515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P04AtanP4 * (q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (25707788569052145792680874356474948149046518020444867803030781311685104792088542682405700206851959228515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25707788569052145792680874356474948149046518020444867803030781311685104792088542682405700206851959228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25707788569052145792680874356474948149046518020444867803030781311685104792088542682405700206851959228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P04AtanP4 * (q11EdgeS000G037082P04AtanDown ^ 2)) = q11EdgeS000G037082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04AtanDown ^ 2) 4 q11EdgeS000G037082P04AtanP4 q11EdgeS000G037082P04AtanP5 q11EdgeS000G037082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6bee8945be4e0cf0 : q11EdgeS000G037082P04AtanP6 = N3.frac (49212753322506203953687562962761905646545129026256316673950873545693805228678287826136650079146322817878596425116062164306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanP6_exact : (q11EdgeS000G037082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G037082P04AtanP6 = N3.frac (49212753322506203953687562962761905646545129026256316673950873545693805228678287826136650079146322817878596425116062164306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6bee8945be4e0cf0
  have hBridge2 : q11EdgeS000G037082P04AtanP5 = N3.frac (25707788569052145792680874356474948149046518020444867803030781311685104792088542682405700206851959228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c563cb123af1693a
  have hBridge3 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43752862525 : Int) * (43752862525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1914312979131549375625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P04AtanDown ^ 2) = (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanDown) := pow_two q11EdgeS000G037082P04AtanDown
  have hBridge10 : (q11EdgeS000G037082P04AtanDown ^ 2) = N3.frac (1914312979131549375625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25707788569052145792680874356474948149046518020444867803030781311685104792088542682405700206851959228515625 : Int) * (1914312979131549375625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (49212753322506203953687562962761905646545129026256316673950873545693805228678287826136650079146322817878596425116062164306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P04AtanP5 * (q11EdgeS000G037082P04AtanDown ^ 2)) = N3.frac (49212753322506203953687562962761905646545129026256316673950873545693805228678287826136650079146322817878596425116062164306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49212753322506203953687562962761905646545129026256316673950873545693805228678287826136650079146322817878596425116062164306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (49212753322506203953687562962761905646545129026256316673950873545693805228678287826136650079146322817878596425116062164306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P04AtanP5 * (q11EdgeS000G037082P04AtanDown ^ 2)) = q11EdgeS000G037082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P04AtanDown ^ 2) 5 q11EdgeS000G037082P04AtanP5 q11EdgeS000G037082P04AtanP6 q11EdgeS000G037082P04AtanP5_exact hBridge19
def q11EdgeS000G037082P04AtanSeries : QI := ⟨((1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Rat) / (9009 * 2 ^ 520)), ((1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G037082P04AtanShifted : QI := ⟨((1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Rat) / (9009 * 2 ^ 520)), ((1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G037082P04AtanPositive : QI := ⟨((4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G037082P04AtanValue : QI := ⟨((1683379035701 : Rat) / 1099511627776), ((1683379035703 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7fce4597aa982f43 : q11EdgeS000G037082P04AtanSeries.lo = N3.frac (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9495da8eafc1d00b : q11EdgeS000G037082P04AtanSeries.hi = N3.frac (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanSeries_exact : atser q11EdgeS000G037082P04AtanRatio = q11EdgeS000G037082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082P04AtanRatio q11EdgeS000G037082P04AtanDown q11EdgeS000G037082P04AtanUp q11EdgeS000G037082P04AtanH0 q11EdgeS000G037082P04AtanP6 q11EdgeS000G037082P04AtanSeries
    q11EdgeS000G037082P04AtanDown_exact q11EdgeS000G037082P04AtanUp_exact q11EdgeS000G037082P04AtanH0_exact q11EdgeS000G037082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P04AtanDown = N3.frac (43752862525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082P04AtanUp = N3.frac (21876431263) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G037082P04AtanH0 = N3.frac (1788555514984503261980838033981965793916288973148850719487039913019625799890786229778660257102148479683452925258255068265193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a46ccaa2b6a2c049
  have hBridge7 : q11EdgeS000G037082P04AtanP6 = N3.frac (49212753322506203953687562962761905646545129026256316673950873545693805228678287826136650079146322817878596425116062164306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6bee8945be4e0cf0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43752862525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43752862525 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (43752862525 : Int) * (1788555514984503261980838033981965793916288973148850719487039913019625799890786229778660257102148479683452925258255068265193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (78254423565447548726861665685104227710471872800355081891463795833535645249564729925668783407671457313727871356133534123191479571592325 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanH0) = N3.frac (78254423565447548726861665685104227710471872800355081891463795833535645249564729925668783407671457313727871356133534123191479571592325) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43752862525 : Int) * (49212753322506203953687562962761905646545129026256316673950873545693805228678287826136650079146322817878596425116062164306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2153198830596350930045303409112003352060310271494179738848237818848400365914487314709337952776919431609912841528059525044262409210205078125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanP6) = N3.frac (2153198830596350930045303409112003352060310271494179738848237818848400365914487314709337952776919431609912841528059525044262409210205078125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2153198830596350930045303409112003352060310271494179738848237818848400365914487314709337952776919431609912841528059525044262409210205078125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2153198830596350930045303409112003352060310271494179738848237818848400365914487314709337952776919431609912841528059525044262409210205078125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanP6) / (13 : Rat)) = N3.frac (2153198830596350930045303409112003352060310271494179738848237818848400365914487314709337952776919431609912841528059525044262409210205078125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((78254423565447548726861665685104227710471872800355081891463795833535645249564729925668783407671457313727871356133534123191479571592325 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2153198830596350930045303409112003352060310271494179738848237818848400365914487314709337952776919431609912841528059525044262409210205078125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanH0) - ((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanP6) / (13 : Rat))) = N3.frac (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((78254423565447548726861665685104227710471872800355081891463795833535645249564729925668783407671457313727871356133534123191479571592325 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2153198830596350930045303409112003352060310271494179738848237818848400365914487314709337952776919431609912841528059525044262409210205078125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1229849310915277387843095443139065843836096660345560722925055668247354748129275219343597915164372075525161484194342073618747975062912842144042025729370431230225 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanH0) + ((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanP6) / (13 : Rat))) = N3.frac (1229849310915277387843095443139065843836096660345560722925055668247354748129275219343597915164372075525161484194342073618747975062912842144042025729370431230225) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21876431263 : Int) * 1099511627776 - (43752862525 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G037082P04AtanUp - q11EdgeS000G037082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1229849310915277387843095443139065843836096660345560722925055668247354748129275219343597915164372075525161484194342073618747975062912842144042025729370431230225 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanH0) + ((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P04AtanUp - q11EdgeS000G037082P04AtanDown)) = N3.frac (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082P04AtanSeries.lo = N3.frac (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fce4597aa982f43
  have hBridge52 : q11EdgeS000G037082P04AtanSeries.hi = N3.frac (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9495da8eafc1d00b
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanH0) - ((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanP6) / (13 : Rat))) = q11EdgeS000G037082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanH0) + ((q11EdgeS000G037082P04AtanDown * q11EdgeS000G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P04AtanUp - q11EdgeS000G037082P04AtanDown)) = q11EdgeS000G037082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c24c6a0dfdbb7b8c : q11EdgeS000G037082P04AtanShifted.lo = N3.frac (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd3da73a5e57d339 : q11EdgeS000G037082P04AtanShifted.hi = N3.frac (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanShifted_exact : atanS q11EdgeS000G037082P04AtanReduced = q11EdgeS000G037082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082P04AtanReduced q11EdgeS000G037082P04AtanRatio q11EdgeS000G037082P04AtanIndex q11EdgeS000G037082P04AtanSeries q11EdgeS000G037082P04AtanShifted
    q11EdgeS000G037082P04AtanIndex_exact q11EdgeS000G037082P04AtanRatio_exact q11EdgeS000G037082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P04AtanSeries.lo = N3.frac (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fce4597aa982f43
  have hBridge5 : q11EdgeS000G037082P04AtanSeries.hi = N3.frac (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9495da8eafc1d00b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082P04AtanSeries.lo) = N3.frac (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082P04AtanSeries.hi) = N3.frac (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082P04AtanShifted.lo = N3.frac (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c24c6a0dfdbb7b8c
  have hBridge17 : q11EdgeS000G037082P04AtanShifted.hi = N3.frac (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd3da73a5e57d339
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082P04AtanSeries.lo) = q11EdgeS000G037082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082P04AtanSeries.hi) = q11EdgeS000G037082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_83a578d217135f44 : q11EdgeS000G037082P04AtanPositive.lo = N3.frac (4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9c2e434e4445945 : q11EdgeS000G037082P04AtanPositive.hi = N3.frac (4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P04AtanPositive_exact : atanP q11EdgeS000G037082P04AtanMagnitude = q11EdgeS000G037082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082P04AtanMagnitude q11EdgeS000G037082P04AtanReduced q11EdgeS000G037082P04AtanShifted q11EdgeS000G037082P04AtanPositive
    q11EdgeS000G037082P04AtanReduced_exact q11EdgeS000G037082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P04AtanMagnitude = N3.frac (2069568611267999348131) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (2069568611267999348131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1987214274442999348130 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082P04AtanShifted.lo = N3.frac (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c24c6a0dfdbb7b8c
  have hBridge24 : q11EdgeS000G037082P04AtanShifted.hi = N3.frac (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd3da73a5e57d339
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1229849310943401220532892217151582653279303295594049843592324393345444893178540193338625183636035913207660483362520954441220727328577932956936733891694799425809 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P04AtanShifted.hi) = N3.frac (4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1229849310915277384858761863932523454793306135316324076969465631956421630085617602419715008006892657338019081645531741407408776705022340432694326564026192948975 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P04AtanShifted.lo) = N3.frac (4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082P04AtanPositive.lo = N3.frac (4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83a578d217135f44
  have hBridge46 : q11EdgeS000G037082P04AtanPositive.hi = N3.frac (4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9c2e434e4445945
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P04AtanShifted.hi) = q11EdgeS000G037082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P04AtanShifted.lo) = q11EdgeS000G037082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082P04AtanValue_exact : atanI q11EdgeS000G037082P04AtanArgument = q11EdgeS000G037082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082P04AtanArgument q11EdgeS000G037082P04AtanMagnitude q11EdgeS000G037082P04AtanPositive q11EdgeS000G037082P04AtanValue
    q11EdgeS000G037082P04AtanMagnitude_exact q11EdgeS000G037082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P04AtanArgument = N3.frac (2069568611267999348131) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (2069568611267999348131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069568611267999348131 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P04AtanPositive.lo = N3.frac (4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83a578d217135f44
  have hBridge10 : q11EdgeS000G037082P04AtanPositive.hi = N3.frac (4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9c2e434e4445945
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1683379035701 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1534311876800356250312987805558308649321016545929758380947821493786559413308031059521848959121361199425931589411589146745724747210088132329781473596374923200112748749737951232 rfl
  have hInt13 : (4514987025602434810366990936919555039545743044758693485368266495571202041335507893260270881347148727964146308482411256619203595383761420287157226154403828422030323637591311807 : Int) * 1099511627776 < ((1683379035701 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1414685721853277960381894792313675426910956273350438687897675699731247523872940246972489067055045855751302224318929721226479079212100018271962196908893915199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G037082P04AtanPositive.lo) = N3.frac (1683379035701) 1099511627776 := root129_rdn_cert (1683379035701 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1683379035703 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1534312205942698715336789503947676972923905299505476705840756791403075127129793290785736489103159405372046973120765266037019717123893939887360731955686008505878453218101428223 rfl
  have hInt17 : (4514987025605116908357860722087187224126705895427127289437672014859885060894987548924563843609990616802301268277770565171782340920267140439953350355452891588372362607793437249 : Int) * 1099511627776 ≤ (1683379035703 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1414685392710935495358093093924307103308067519774720363004740402114731810051178015708601537073247649805186840609753601935184109298294210714382938549582829894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G037082P04AtanPositive.hi) = N3.frac (1683379035703) 1099511627776 := root129_rup_cert (1683379035703 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082P04AtanValue.lo = N3.frac (1683379035701) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G037082P04AtanValue.hi = N3.frac (1683379035703) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683379035701 : Int) * 1099511627776 = (1683379035701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082P04AtanPositive.lo) = q11EdgeS000G037082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683379035703 : Int) * 1099511627776 = (1683379035703 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082P04AtanPositive.hi) = q11EdgeS000G037082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082P04 : EV := ⟨⟨((-791070673263 : Rat) / 1099511627776), ((-791070671991 : Rat) / 1099511627776)⟩, ⟨((1108660386685 : Rat) / 2199023255552), ((1108660388221 : Rat) / 2199023255552)⟩, ⟨((1683379035701 : Rat) / 1099511627776), ((1683379035703 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G037082P04AtU_exact : edge q11EdgeS000G037082P04U q11EdgeS000G037082Y = q11EdgeS000G037082P04 := by
  refine q11Edge082_exact q11EdgeS000G037082P04U q11EdgeS000G037082Y q11EdgeS000G037082P04LogArgument q11EdgeS000G037082P04AtanArgument q11EdgeS000G037082P04LogValue q11EdgeS000G037082P04AtanValue q11EdgeS000G037082P04
    q11EdgeS000G037082P04LogArgument_exact q11EdgeS000G037082P04AtanArgument_exact q11EdgeS000G037082P04LogValue_exact q11EdgeS000G037082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P04U = N3.frac (2069568611267999348131) (1251034646447456845000) := rfl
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
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (2069568611267999348131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069568611267999348131 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082P04LogValue.lo = N3.frac (1108660386685) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082P04LogValue.hi = N3.frac (1108660388221) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1108660386685 : Int) * (2199023255552 : Int) = (1108660386685 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.lo) = N3.frac (1108660386685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1108660388221 : Int) * (2199023255552 : Int) = (1108660388221 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.hi) = N3.frac (1108660388221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082P04AtanValue.lo = N3.frac (1683379035701) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G037082P04AtanValue.hi = N3.frac (1683379035703) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1108660386685 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090362868867 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1090362868867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2069568611267999348131 : Int) * (-1090362868867 : Int) * (2751054281039231862602926653440000 : Int) = (-2256580768299268871819603034537577 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2256580768299268871819603034537577) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (104842007661556092324806656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (1683379035701 : Int) * (104842007661556092324806656 : Int) = (10566582630355476676015625 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082P04AtanValue.lo) = N3.frac (10566582630355476676015625) (104842007661556092324806656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (104842007661556092324806656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2256580768299268871819603034537577 : Int) * 104842007661556092324806656 + (10566582630355476676015625 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (-1979313640078741163840953034537577 : Int) * 2751054281039231862602926653440000 * 104842007661556092324806656 := rfl
  have hBridge57 : ((q11EdgeS000G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P04AtanValue.lo)) = N3.frac (-1979313640078741163840953034537577) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1108660388221 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090362867331 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090362867331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2069568611267999348131 : Int) * (-1090362867331 : Int) * (2751054281039231862602926653440000 : Int) = (-2256580765120411484911956035808361 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2256580765120411484911956035808361) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (1683379035703 : Int) * (4298522314123799785317072896 : Int) = (433229887845089258321796875 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082P04AtanValue.hi) = N3.frac (433229887845089258321796875) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2256580765120411484911956035808361 : Int) * 4298522314123799785317072896 + (433229887845089258321796875 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (-1979313636899554359586006035808361 : Int) * 2751054281039231862602926653440000 * 4298522314123799785317072896 := rfl
  have hBridge77 : ((q11EdgeS000G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P04AtanValue.hi)) = N3.frac (-1979313636899554359586006035808361) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-791070673263 : Int) * 2751054281039231862602926653440000 ≤ (-1979313640078741163840953034537577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2547074997915715995410240265781248 rfl
  have hInt80 : (-1979313640078741163840953034537577 : Int) * 1099511627776 < ((-791070673263 : Int)+1) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203979283123515867192686387658751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P04AtanValue.lo))) = N3.frac (-791070673263) 1099511627776 := root129_rdn_cert (-791070673263 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-791070671991 : Int)-1) * 2751054281039231862602926653440000 < (-1979313636899554359586006035808361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1509941947388276100456551351844863 rfl
  have hInt84 : (-1979313636899554359586006035808361 : Int) * 1099511627776 ≤ (-791070671991 : Int) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1241112333650955762146375301595136 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P04AtanValue.hi))) = N3.frac (-791070671991) 1099511627776 := root129_rup_cert (-791070671991 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082P04.g.lo = N3.frac (-791070673263) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-791070673263 : Int) * 1099511627776 = (-791070673263 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P04AtanValue.lo))) = q11EdgeS000G037082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082P04.g.hi = N3.frac (-791070671991) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-791070671991 : Int) * 1099511627776 = (-791070671991 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P04AtanValue.hi))) = q11EdgeS000G037082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082P04.l.lo = N3.frac (1108660386685) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1108660386685 : Int) * 2199023255552 = (1108660386685 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.lo) = q11EdgeS000G037082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082P04.l.hi = N3.frac (1108660388221) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1108660388221 : Int) * 2199023255552 = (1108660388221 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P04LogValue.hi) = q11EdgeS000G037082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082P04.a.lo = N3.frac (1683379035701) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1683379035701 : Int) * 1099511627776 = (1683379035701 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G037082P04AtanValue.lo = q11EdgeS000G037082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082P04.a.hi = N3.frac (1683379035703) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1683379035703 : Int) * 1099511627776 = (1683379035703 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G037082P04AtanValue.hi = q11EdgeS000G037082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082P04_exact : edge (q11EdgeS000G037082X - pinnedEdge 4) q11EdgeS000G037082Y = q11EdgeS000G037082P04 := by
  rw [q11EdgeS000G037082P04U_exact]
  exact q11EdgeS000G037082P04AtU_exact

end Li2Lean.P0.Q11Data
end
