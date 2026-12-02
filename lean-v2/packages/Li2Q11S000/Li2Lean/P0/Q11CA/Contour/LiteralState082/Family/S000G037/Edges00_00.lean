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
def q11EdgeS000G037082P00U : Rat := ((2695085934491727770631 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082P00LogArgument : Rat := ((7270270431089035103291994009117733346138161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082P00AtanArgument : Rat := ((2695085934491727770631 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082P00U_exact : q11EdgeS000G037082X - pinnedEdge 0 = q11EdgeS000G037082P00U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 32 - (8 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (2695085934491727770631 : Int) * 1251034646447456845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G037082X - pinnedEdge 0) = N3.frac (2695085934491727770631) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082P00U = N3.frac (2695085934491727770631) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695085934491727770631 : Int) * 1251034646447456845000 = (2695085934491727770631 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X - pinnedEdge 0) = q11EdgeS000G037082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082P00LogArgument_exact : q11EdgeS000G037082P00U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082P00LogArgument := by
  have hBridge1 : q11EdgeS000G037082P00U = N3.frac (2695085934491727770631) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695085934491727770631 : Int) * (2695085934491727770631 : Int) * (1565087686611913347569921368137354025000000 : Int) = (7263488194295149552211369009117733346138161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082P00U * q11EdgeS000G037082P00U) = N3.frac (7263488194295149552211369009117733346138161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00U ^ 2) = (q11EdgeS000G037082P00U * q11EdgeS000G037082P00U) := pow_two q11EdgeS000G037082P00U
  have hBridge8 : (q11EdgeS000G037082P00U ^ 2) = N3.frac (7263488194295149552211369009117733346138161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7263488194295149552211369009117733346138161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (7270270431089035103291994009117733346138161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082P00U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (7270270431089035103291994009117733346138161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082P00LogArgument = N3.frac (7270270431089035103291994009117733346138161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7270270431089035103291994009117733346138161 : Int) * 1565087686611913347569921368137354025000000 = (7270270431089035103291994009117733346138161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082P00U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082P00AtanArgument_exact : q11EdgeS000G037082P00U / q11EdgeS000G037082Y = q11EdgeS000G037082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G037082P00U = N3.frac (2695085934491727770631) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695085934491727770631 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (2695085934491727770631 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082P00U / q11EdgeS000G037082Y) = N3.frac (2695085934491727770631) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082P00AtanArgument = N3.frac (2695085934491727770631) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2695085934491727770631 : Int) * 82354336825000000000 = (2695085934491727770631 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082P00U / q11EdgeS000G037082Y) = q11EdgeS000G037082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082P00LogK : Int := 2
def q11EdgeS000G037082P00LogDown : Rat := ((319221206599 : Rat) / 274877906944)
def q11EdgeS000G037082P00LogUp : Rat := ((1276884826397 : Rat) / 1099511627776)
def q11EdgeS000G037082P00LogY : Rat := ((44343299655 : Rat) / 594099113543)
theorem q11EdgeS000G037082P00LogK_exact : logRed q11EdgeS000G037082P00LogArgument = q11EdgeS000G037082P00LogK := by
  have hBridge1 : q11EdgeS000G037082P00LogArgument = N3.frac (7270270431089035103291994009117733346138161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (249471806218272485202342388475694860311441 : Int) * 7270270431089035103291994009117733346138161 + (-1158866376404391648463026302984857230853803 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082P00LogArgument.num = (7270270431089035103291994009117733346138161 : Int) ∧ q11EdgeS000G037082P00LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (249471806218272485202342388475694860311441) (-1158866376404391648463026302984857230853803) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7270270431089035103291994009117733346138161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7270270431089035103291994009117733346138161 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7270270431089035103291994009117733346138161 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6260350746447653390279685472549416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7270270431089035103291994009117733346138161 : Int) * 1 * (6260350746447653390279685472549416100000000 : Int) = (7270270431089035103291994009117733346138161 : Int) * 1565087686611913347569921368137354025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082P00LogArgument / pow2z (2 : Int)) = N3.frac (7270270431089035103291994009117733346138161) (6260350746447653390279685472549416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6260350746447653390279685472549416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6260350746447653390279685472549416099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7270270431089035103291994009117733346138161 : Int) * 3 ≤ (4 : Int) * 6260350746447653390279685472549416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3230591692523508251242759862844464361585517 rfl
  have hBridge42 : (q11EdgeS000G037082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6260350746447653390279685472549416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6260350746447653390279685472549416099999999 rfl
  have hInt45 : (2 : Int) * 6260350746447653390279685472549416100000000 ≤ (7270270431089035103291994009117733346138161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9290109800371798529316611082254367838414483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G037082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G037082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7270270431089035103291994009117733346138161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G037082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G037082P00LogDown_exact : rdn (q11EdgeS000G037082P00LogArgument / pow2z q11EdgeS000G037082P00LogK) = q11EdgeS000G037082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P00LogArgument = N3.frac (7270270431089035103291994009117733346138161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6260350746447653390279685472549416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7270270431089035103291994009117733346138161 : Int) * 1 * (6260350746447653390279685472549416100000000 : Int) = (7270270431089035103291994009117733346138161 : Int) * 1565087686611913347569921368137354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P00LogArgument / pow2z q11EdgeS000G037082P00LogK) = N3.frac (7270270431089035103291994009117733346138161) (6260350746447653390279685472549416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6260350746447653390279685472549416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276884826396 : Int) * 6260350746447653390279685472549416100000000 ≤ (7270270431089035103291994009117733346138161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2545309856927610692134776660217268901159936 rfl
  have hInt18 : (7270270431089035103291994009117733346138161 : Int) * 1099511627776 < ((1276884826396 : Int)+1) * 6260350746447653390279685472549416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3715040889520042698144908812332147198840063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082P00LogArgument / pow2z q11EdgeS000G037082P00LogK)) = N3.frac (1276884826396) 1099511627776 := root129_rdn_cert (1276884826396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P00LogDown = N3.frac (319221206599) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276884826396 : Int) * 274877906944 = (319221206599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082P00LogArgument / pow2z q11EdgeS000G037082P00LogK)) = q11EdgeS000G037082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P00LogUp_exact : rup (q11EdgeS000G037082P00LogArgument / pow2z q11EdgeS000G037082P00LogK) = q11EdgeS000G037082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P00LogArgument = N3.frac (7270270431089035103291994009117733346138161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6260350746447653390279685472549416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7270270431089035103291994009117733346138161 : Int) * 1 * (6260350746447653390279685472549416100000000 : Int) = (7270270431089035103291994009117733346138161 : Int) * 1565087686611913347569921368137354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P00LogArgument / pow2z q11EdgeS000G037082P00LogK) = N3.frac (7270270431089035103291994009117733346138161) (6260350746447653390279685472549416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6260350746447653390279685472549416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276884826397 : Int)-1) * 6260350746447653390279685472549416100000000 < (7270270431089035103291994009117733346138161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2545309856927610692134776660217268901159935 rfl
  have hInt18 : (7270270431089035103291994009117733346138161 : Int) * 1099511627776 ≤ (1276884826397 : Int) * 6260350746447653390279685472549416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3715040889520042698144908812332147198840064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082P00LogArgument / pow2z q11EdgeS000G037082P00LogK)) = N3.frac (1276884826397) 1099511627776 := root129_rup_cert (1276884826397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P00LogUp = N3.frac (1276884826397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276884826397 : Int) * 1099511627776 = (1276884826397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082P00LogArgument / pow2z q11EdgeS000G037082P00LogK)) = q11EdgeS000G037082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P00LogY_exact : logCoordinate q11EdgeS000G037082P00LogDown = q11EdgeS000G037082P00LogY := by
  have hBridge1 : q11EdgeS000G037082P00LogDown = N3.frac (319221206599) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319221206599 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44343299655 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082P00LogDown - (1 : Rat)) = N3.frac (44343299655) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319221206599 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594099113543 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082P00LogDown + (1 : Rat)) = N3.frac (594099113543) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44343299655 : Int) * 274877906944 * (594099113543 : Int) = (44343299655 : Int) * 274877906944 * (594099113543 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082P00LogDown - (1 : Rat)) / (q11EdgeS000G037082P00LogDown + (1 : Rat))) = N3.frac (44343299655) (594099113543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082P00LogDown = ((q11EdgeS000G037082P00LogDown - (1 : Rat)) / (q11EdgeS000G037082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082P00LogDown = N3.frac (44343299655) (594099113543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt23 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44343299655 : Int) * 594099113543 = (44343299655 : Int) * 594099113543 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082P00LogDown = q11EdgeS000G037082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082P00LogH0 : Rat := ((422559837355679247771578814352864120724044526582480799321734606067865260185075474756975296069456806176154411858222013148 : Rat) / 421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173)
def q11EdgeS000G037082P00LogH1 : Rat := ((1198994004344297011442140330588235422932175941532755414192304567360368224533895121282544926849197 : Rat) / 3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831)
def q11EdgeS000G037082P00LogH2 : Rat := ((3399197639215105480612754999972852441512442178078416562135973538571479648 : Rat) / 16928331525914981107138520753673938005505721760881379291080819194516478865)
def q11EdgeS000G037082P00LogH3 : Rat := ((1376304715045592055849569120116835787008768177111 : Rat) / 9592379287069192937494252799987552042571588453677)
def q11EdgeS000G037082P00LogH4 : Rat := ((3900188277857000574212564 : Rat) / 34942421914545262195272051)
def q11EdgeS000G037082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P00LogP1 : Rat := ((1966328224293123119025 : Rat) / 352953756712578406012849)
def q11EdgeS000G037082P00LogP2 : Rat := ((3866446685651746700177458886106944316950625 : Rat) / 124576354377521986201224062337500675877553096801)
def q11EdgeS000G037082P00LogP3 : Rat := ((7602703245721630283499916924046954362510785309836565376923140625 : Rat) / 43969692275103847031528625334218020793521355223068517639170958946796049)
def q11EdgeS000G037082P00LogP4 : Rat := ((14949409972987376962146423405016181306349911947427215248086614745935535737698687890625 : Rat) / 15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601)
def q11EdgeS000G037082P00LogP5 : Rat := ((29395446766414174595261392894035289466603626177253122756099849729236820883279772984121556170149998056640625 : Rat) / 5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249)
def q11EdgeS000G037082P00LogP6 : Rat := ((57801096642506211821630926977428567400458210939947625545907375533946311179793325977173142272966929836648712594960188613525390625 : Rat) / 1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401)
theorem q11EdgeS000G037082P00LogH6_exact : hsum (q11EdgeS000G037082P00LogY ^ 2) 6 0 = q11EdgeS000G037082P00LogH6 := by
  have hBridge1 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt2 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge6 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge8 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082P00LogH5_exact : hsum (q11EdgeS000G037082P00LogY ^ 2) 5 1 = q11EdgeS000G037082P00LogH5 := by
  have hBridge1 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt2 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge6 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge8 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1966328224293123119025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 352953756712578406012849 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH6)) = q11EdgeS000G037082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 5 0 q11EdgeS000G037082P00LogH6 q11EdgeS000G037082P00LogH5 q11EdgeS000G037082P00LogH6_exact hBridge32
theorem q11EdgeS000G037082P00LogH4_exact : hsum (q11EdgeS000G037082P00LogY ^ 2) 4 2 = q11EdgeS000G037082P00LogH4 := by
  have hBridge1 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt2 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge6 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge8 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P00LogH4 = N3.frac (3900188277857000574212564) (34942421914545262195272051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3882491323838362466141339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1966328224293123119025 : Int) * (1 : Int) * (3882491323838362466141339 : Int) = (1966328224293123119025 : Int) * 352953756712578406012849 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH5) = N3.frac (1966328224293123119025) (3882491323838362466141339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3882491323838362466141339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34942421914545262195272051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3882491323838362466141339 + (1966328224293123119025 : Int) * 9) * (34942421914545262195272051 : Int) = (3900188277857000574212564 : Int) * 9 * 3882491323838362466141339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH5)) = N3.frac (3900188277857000574212564) (34942421914545262195272051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34942421914545262195272051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34942421914545262195272051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3900188277857000574212564 : Int) * 34942421914545262195272051 = (3900188277857000574212564 : Int) * 34942421914545262195272051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH5)) = q11EdgeS000G037082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 4 1 q11EdgeS000G037082P00LogH5 q11EdgeS000G037082P00LogH4 q11EdgeS000G037082P00LogH5_exact hBridge32
theorem q11EdgeS000G037082P00LogH3_exact : hsum (q11EdgeS000G037082P00LogY ^ 2) 3 3 = q11EdgeS000G037082P00LogH3 := by
  have hBridge1 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt2 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge6 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge8 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P00LogH3 = N3.frac (1376304715045592055849569120116835787008768177111) (9592379287069192937494252799987552042571588453677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P00LogH4 = N3.frac (3900188277857000574212564) (34942421914545262195272051) := rfl
  have hInt19 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34942421914545262195272051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1370339898152741848213464685712507434653084064811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1966328224293123119025 : Int) * (3900188277857000574212564 : Int) * (1370339898152741848213464685712507434653084064811 : Int) = (852116698978601090872062057761193193669158900 : Int) * 352953756712578406012849 * 34942421914545262195272051 := rfl
  have hBridge23 : ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH4) = N3.frac (852116698978601090872062057761193193669158900) (1370339898152741848213464685712507434653084064811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1370339898152741848213464685712507434653084064811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9592379287069192937494252799987552042571588453677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1370339898152741848213464685712507434653084064811 + (852116698978601090872062057761193193669158900 : Int) * 7) * (9592379287069192937494252799987552042571588453677 : Int) = (1376304715045592055849569120116835787008768177111 : Int) * 7 * 1370339898152741848213464685712507434653084064811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH4)) = N3.frac (1376304715045592055849569120116835787008768177111) (9592379287069192937494252799987552042571588453677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9592379287069192937494252799987552042571588453677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9592379287069192937494252799987552042571588453677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1376304715045592055849569120116835787008768177111 : Int) * 9592379287069192937494252799987552042571588453677 = (1376304715045592055849569120116835787008768177111 : Int) * 9592379287069192937494252799987552042571588453677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH4)) = q11EdgeS000G037082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 3 2 q11EdgeS000G037082P00LogH4 q11EdgeS000G037082P00LogH3 q11EdgeS000G037082P00LogH4_exact hBridge32
theorem q11EdgeS000G037082P00LogH2_exact : hsum (q11EdgeS000G037082P00LogY ^ 2) 2 4 = q11EdgeS000G037082P00LogH2 := by
  have hBridge1 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt2 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge6 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge8 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P00LogH2 = N3.frac (3399197639215105480612754999972852441512442178078416562135973538571479648) (16928331525914981107138520753673938005505721760881379291080819194516478865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P00LogH3 = N3.frac (1376304715045592055849569120116835787008768177111) (9592379287069192937494252799987552042571588453677) := rfl
  have hInt19 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9592379287069192937494252799987552042571588453677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3385666305182996221427704150734787601101144352176275858216163838903295773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1966328224293123119025 : Int) * (1376304715045592055849569120116835787008768177111 : Int) * (3385666305182996221427704150734787601101144352176275858216163838903295773 : Int) = (2706266806421851837010169847612968082259565180428140783961939933636775 : Int) * 352953756712578406012849 * 9592379287069192937494252799987552042571588453677 := rfl
  have hBridge23 : ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH3) = N3.frac (2706266806421851837010169847612968082259565180428140783961939933636775) (3385666305182996221427704150734787601101144352176275858216163838903295773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3385666305182996221427704150734787601101144352176275858216163838903295773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16928331525914981107138520753673938005505721760881379291080819194516478865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3385666305182996221427704150734787601101144352176275858216163838903295773 + (2706266806421851837010169847612968082259565180428140783961939933636775 : Int) * 5) * (16928331525914981107138520753673938005505721760881379291080819194516478865 : Int) = (3399197639215105480612754999972852441512442178078416562135973538571479648 : Int) * 5 * 3385666305182996221427704150734787601101144352176275858216163838903295773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH3)) = N3.frac (3399197639215105480612754999972852441512442178078416562135973538571479648) (16928331525914981107138520753673938005505721760881379291080819194516478865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16928331525914981107138520753673938005505721760881379291080819194516478865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16928331525914981107138520753673938005505721760881379291080819194516478865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3399197639215105480612754999972852441512442178078416562135973538571479648 : Int) * 16928331525914981107138520753673938005505721760881379291080819194516478865 = (3399197639215105480612754999972852441512442178078416562135973538571479648 : Int) * 16928331525914981107138520753673938005505721760881379291080819194516478865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH3)) = q11EdgeS000G037082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 2 3 q11EdgeS000G037082P00LogH3 q11EdgeS000G037082P00LogH2 q11EdgeS000G037082P00LogH3_exact hBridge32
theorem q11EdgeS000G037082P00LogH1_exact : hsum (q11EdgeS000G037082P00LogY ^ 2) 1 5 = q11EdgeS000G037082P00LogH1 := by
  have hBridge1 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt2 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge6 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge8 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P00LogH1 = N3.frac (1198994004344297011442140330588235422932175941532755414192304567360368224533895121282544926849197) (3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P00LogH2 = N3.frac (3399197639215105480612754999972852441512442178078416562135973538571479648) (16928331525914981107138520753673938005505721760881379291080819194516478865) := rfl
  have hInt19 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16928331525914981107138520753673938005505721760881379291080819194516478865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1194983641389533482725427274582906230090181883172811911385740372697366164122044167236946285387277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1966328224293123119025 : Int) * (3399197639215105480612754999972852441512442178078416562135973538571479648 : Int) * (1194983641389533482725427274582906230090181883172811911385740372697366164122044167236946285387277 : Int) = (1336787651587842905571018668443064280664686119981167602188064887667353470616984681866213820640 : Int) * 352953756712578406012849 * 16928331525914981107138520753673938005505721760881379291080819194516478865 := rfl
  have hBridge23 : ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH2) = N3.frac (1336787651587842905571018668443064280664686119981167602188064887667353470616984681866213820640) (1194983641389533482725427274582906230090181883172811911385740372697366164122044167236946285387277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1194983641389533482725427274582906230090181883172811911385740372697366164122044167236946285387277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1194983641389533482725427274582906230090181883172811911385740372697366164122044167236946285387277 + (1336787651587842905571018668443064280664686119981167602188064887667353470616984681866213820640 : Int) * 3) * (3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831 : Int) = (1198994004344297011442140330588235422932175941532755414192304567360368224533895121282544926849197 : Int) * 3 * 1194983641389533482725427274582906230090181883172811911385740372697366164122044167236946285387277 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH2)) = N3.frac (1198994004344297011442140330588235422932175941532755414192304567360368224533895121282544926849197) (3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1198994004344297011442140330588235422932175941532755414192304567360368224533895121282544926849197 : Int) * 3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831 = (1198994004344297011442140330588235422932175941532755414192304567360368224533895121282544926849197 : Int) * 3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH2)) = q11EdgeS000G037082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 1 4 q11EdgeS000G037082P00LogH2 q11EdgeS000G037082P00LogH1 q11EdgeS000G037082P00LogH2_exact hBridge32
theorem q11EdgeS000G037082P00LogH0_exact : hsum (q11EdgeS000G037082P00LogY ^ 2) 0 6 = q11EdgeS000G037082P00LogH0 := by
  have hBridge1 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt2 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge6 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge8 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P00LogH0 = N3.frac (422559837355679247771578814352864120724044526582480799321734606067865260185075474756975296069456806176154411858222013148) (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P00LogH1 = N3.frac (1198994004344297011442140330588235422932175941532755414192304567360368224533895121282544926849197) (3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831) := rfl
  have hInt19 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1966328224293123119025 : Int) * (1198994004344297011442140330588235422932175941532755414192304567360368224533895121282544926849197 : Int) * (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 : Int) = (785871917166807563094402071656414707163960857236833404809095313538435094957063855593882677664720560027951696818890975 : Int) * 352953756712578406012849 * 3584950924168600448176281823748718690270545649518435734157221118092098492366132501710838856161831 := rfl
  have hBridge23 : ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH1) = N3.frac (785871917166807563094402071656414707163960857236833404809095313538435094957063855593882677664720560027951696818890975) (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 + (785871917166807563094402071656414707163960857236833404809095313538435094957063855593882677664720560027951696818890975 : Int) * 1) * (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 : Int) = (422559837355679247771578814352864120724044526582480799321734606067865260185075474756975296069456806176154411858222013148 : Int) * 1 * 421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH1)) = N3.frac (422559837355679247771578814352864120724044526582480799321734606067865260185075474756975296069456806176154411858222013148) (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (422559837355679247771578814352864120724044526582480799321734606067865260185075474756975296069456806176154411858222013148 : Int) * 421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 = (422559837355679247771578814352864120724044526582480799321734606067865260185075474756975296069456806176154411858222013148 : Int) * 421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P00LogY ^ 2) * q11EdgeS000G037082P00LogH1)) = q11EdgeS000G037082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 0 5 q11EdgeS000G037082P00LogH1 q11EdgeS000G037082P00LogH0 q11EdgeS000G037082P00LogH1_exact hBridge32
theorem q11EdgeS000G037082P00LogP0_exact : (q11EdgeS000G037082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P00LogP0 := by
  have hBridge1 : q11EdgeS000G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082P00LogP1_exact : (q11EdgeS000G037082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P00LogP1 := by
  have hBridge1 : q11EdgeS000G037082P00LogP1 = N3.frac (1966328224293123119025) (352953756712578406012849) := rfl
  have hBridge2 : q11EdgeS000G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt4 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge8 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge10 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1966328224293123119025 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 1 * 352953756712578406012849 := rfl
  have hBridge15 : (q11EdgeS000G037082P00LogP0 * (q11EdgeS000G037082P00LogY ^ 2)) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1966328224293123119025 : Int) * 352953756712578406012849 = (1966328224293123119025 : Int) * 352953756712578406012849 := rfl
  have hBridge19 : (q11EdgeS000G037082P00LogP0 * (q11EdgeS000G037082P00LogY ^ 2)) = q11EdgeS000G037082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 0 q11EdgeS000G037082P00LogP0 q11EdgeS000G037082P00LogP1 q11EdgeS000G037082P00LogP0_exact hBridge19
theorem q11EdgeS000G037082P00LogP2_exact : (q11EdgeS000G037082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P00LogP2 := by
  have hBridge1 : q11EdgeS000G037082P00LogP2 = N3.frac (3866446685651746700177458886106944316950625) (124576354377521986201224062337500675877553096801) := rfl
  have hBridge2 : q11EdgeS000G037082P00LogP1 = N3.frac (1966328224293123119025) (352953756712578406012849) := rfl
  have hBridge3 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt4 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge8 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge10 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge9.trans hBridge8
  have hInt11 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124576354377521986201224062337500675877553096801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1966328224293123119025 : Int) * (1966328224293123119025 : Int) * (124576354377521986201224062337500675877553096801 : Int) = (3866446685651746700177458886106944316950625 : Int) * 352953756712578406012849 * 352953756712578406012849 := rfl
  have hBridge15 : (q11EdgeS000G037082P00LogP1 * (q11EdgeS000G037082P00LogY ^ 2)) = N3.frac (3866446685651746700177458886106944316950625) (124576354377521986201224062337500675877553096801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124576354377521986201224062337500675877553096801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124576354377521986201224062337500675877553096801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3866446685651746700177458886106944316950625 : Int) * 124576354377521986201224062337500675877553096801 = (3866446685651746700177458886106944316950625 : Int) * 124576354377521986201224062337500675877553096801 := rfl
  have hBridge19 : (q11EdgeS000G037082P00LogP1 * (q11EdgeS000G037082P00LogY ^ 2)) = q11EdgeS000G037082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 1 q11EdgeS000G037082P00LogP1 q11EdgeS000G037082P00LogP2 q11EdgeS000G037082P00LogP1_exact hBridge19
theorem q11EdgeS000G037082P00LogP3_exact : (q11EdgeS000G037082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P00LogP3 := by
  have hBridge1 : q11EdgeS000G037082P00LogP3 = N3.frac (7602703245721630283499916924046954362510785309836565376923140625) (43969692275103847031528625334218020793521355223068517639170958946796049) := rfl
  have hBridge2 : q11EdgeS000G037082P00LogP2 = N3.frac (3866446685651746700177458886106944316950625) (124576354377521986201224062337500675877553096801) := rfl
  have hBridge3 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt4 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge8 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge10 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge9.trans hBridge8
  have hInt11 : (124576354377521986201224062337500675877553096801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43969692275103847031528625334218020793521355223068517639170958946796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3866446685651746700177458886106944316950625 : Int) * (1966328224293123119025 : Int) * (43969692275103847031528625334218020793521355223068517639170958946796049 : Int) = (7602703245721630283499916924046954362510785309836565376923140625 : Int) * 124576354377521986201224062337500675877553096801 * 352953756712578406012849 := rfl
  have hBridge15 : (q11EdgeS000G037082P00LogP2 * (q11EdgeS000G037082P00LogY ^ 2)) = N3.frac (7602703245721630283499916924046954362510785309836565376923140625) (43969692275103847031528625334218020793521355223068517639170958946796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43969692275103847031528625334218020793521355223068517639170958946796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43969692275103847031528625334218020793521355223068517639170958946796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7602703245721630283499916924046954362510785309836565376923140625 : Int) * 43969692275103847031528625334218020793521355223068517639170958946796049 = (7602703245721630283499916924046954362510785309836565376923140625 : Int) * 43969692275103847031528625334218020793521355223068517639170958946796049 := rfl
  have hBridge19 : (q11EdgeS000G037082P00LogP2 * (q11EdgeS000G037082P00LogY ^ 2)) = q11EdgeS000G037082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 2 q11EdgeS000G037082P00LogP2 q11EdgeS000G037082P00LogP3 q11EdgeS000G037082P00LogP2_exact hBridge19
theorem q11EdgeS000G037082P00LogP4_exact : (q11EdgeS000G037082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P00LogP4 := by
  have hBridge1 : q11EdgeS000G037082P00LogP4 = N3.frac (14949409972987376962146423405016181306349911947427215248086614745935535737698687890625) (15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601) := rfl
  have hBridge2 : q11EdgeS000G037082P00LogP3 = N3.frac (7602703245721630283499916924046954362510785309836565376923140625) (43969692275103847031528625334218020793521355223068517639170958946796049) := rfl
  have hBridge3 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt4 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge8 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge10 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge9.trans hBridge8
  have hInt11 : (43969692275103847031528625334218020793521355223068517639170958946796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7602703245721630283499916924046954362510785309836565376923140625 : Int) * (1966328224293123119025 : Int) * (15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601 : Int) = (14949409972987376962146423405016181306349911947427215248086614745935535737698687890625 : Int) * 43969692275103847031528625334218020793521355223068517639170958946796049 * 352953756712578406012849 := rfl
  have hBridge15 : (q11EdgeS000G037082P00LogP3 * (q11EdgeS000G037082P00LogY ^ 2)) = N3.frac (14949409972987376962146423405016181306349911947427215248086614745935535737698687890625) (15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14949409972987376962146423405016181306349911947427215248086614745935535737698687890625 : Int) * 15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601 = (14949409972987376962146423405016181306349911947427215248086614745935535737698687890625 : Int) * 15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601 := rfl
  have hBridge19 : (q11EdgeS000G037082P00LogP3 * (q11EdgeS000G037082P00LogY ^ 2)) = q11EdgeS000G037082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 3 q11EdgeS000G037082P00LogP3 q11EdgeS000G037082P00LogP4 q11EdgeS000G037082P00LogP3_exact hBridge19
theorem q11EdgeS000G037082P00LogP5_exact : (q11EdgeS000G037082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P00LogP5 := by
  have hBridge1 : q11EdgeS000G037082P00LogP5 = N3.frac (29395446766414174595261392894035289466603626177253122756099849729236820883279772984121556170149998056640625) (5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249) := rfl
  have hBridge2 : q11EdgeS000G037082P00LogP4 = N3.frac (14949409972987376962146423405016181306349911947427215248086614745935535737698687890625) (15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601) := rfl
  have hBridge3 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt4 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge8 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge10 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge9.trans hBridge8
  have hInt11 : (15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14949409972987376962146423405016181306349911947427215248086614745935535737698687890625 : Int) * (1966328224293123119025 : Int) * (5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249 : Int) = (29395446766414174595261392894035289466603626177253122756099849729236820883279772984121556170149998056640625 : Int) * 15519268069993941334096458111466314676495868612633920927087537307758002131455119055025276433601 * 352953756712578406012849 := rfl
  have hBridge15 : (q11EdgeS000G037082P00LogP4 * (q11EdgeS000G037082P00LogY ^ 2)) = N3.frac (29395446766414174595261392894035289466603626177253122756099849729236820883279772984121556170149998056640625) (5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29395446766414174595261392894035289466603626177253122756099849729236820883279772984121556170149998056640625 : Int) * 5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249 = (29395446766414174595261392894035289466603626177253122756099849729236820883279772984121556170149998056640625 : Int) * 5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249 := rfl
  have hBridge19 : (q11EdgeS000G037082P00LogP4 * (q11EdgeS000G037082P00LogY ^ 2)) = q11EdgeS000G037082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 4 q11EdgeS000G037082P00LogP4 q11EdgeS000G037082P00LogP5 q11EdgeS000G037082P00LogP4_exact hBridge19
theorem q11EdgeS000G037082P00LogP6_exact : (q11EdgeS000G037082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P00LogP6 := by
  have hBridge1 : q11EdgeS000G037082P00LogP6 = N3.frac (57801096642506211821630926977428567400458210939947625545907375533946311179793325977173142272966929836648712594960188613525390625) (1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401) := rfl
  have hBridge2 : q11EdgeS000G037082P00LogP5 = N3.frac (29395446766414174595261392894035289466603626177253122756099849729236820883279772984121556170149998056640625) (5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249) := rfl
  have hBridge3 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hInt4 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge8 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge10 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge9.trans hBridge8
  have hInt11 : (5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29395446766414174595261392894035289466603626177253122756099849729236820883279772984121556170149998056640625 : Int) * (1966328224293123119025 : Int) * (1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401 : Int) = (57801096642506211821630926977428567400458210939947625545907375533946311179793325977173142272966929836648712594960188613525390625 : Int) * 5477583966733927794915381977678022156063383970457713843076954685121127598572966375342615758334962150858785196901339249 * 352953756712578406012849 := rfl
  have hBridge15 : (q11EdgeS000G037082P00LogP5 * (q11EdgeS000G037082P00LogY ^ 2)) = N3.frac (57801096642506211821630926977428567400458210939947625545907375533946311179793325977173142272966929836648712594960188613525390625) (1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57801096642506211821630926977428567400458210939947625545907375533946311179793325977173142272966929836648712594960188613525390625 : Int) * 1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401 = (57801096642506211821630926977428567400458210939947625545907375533946311179793325977173142272966929836648712594960188613525390625 : Int) * 1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401 := rfl
  have hBridge19 : (q11EdgeS000G037082P00LogP5 * (q11EdgeS000G037082P00LogY ^ 2)) = q11EdgeS000G037082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00LogY ^ 2) 5 q11EdgeS000G037082P00LogP5 q11EdgeS000G037082P00LogP6 q11EdgeS000G037082P00LogP5_exact hBridge19
def q11EdgeS000G037082P00LogPositive : QI := ⟨((844343366639 : Rat) / 549755813888), ((52771460415 : Rat) / 34359738368)⟩
theorem q11EdgeS000G037082P00LogPositive_exact : logPos q11EdgeS000G037082P00LogArgument q11EdgeS000G037082P00LogK = q11EdgeS000G037082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082P00LogArgument q11EdgeS000G037082P00LogK q11EdgeS000G037082P00LogDown q11EdgeS000G037082P00LogUp q11EdgeS000G037082P00LogY q11EdgeS000G037082P00LogH0 q11EdgeS000G037082P00LogP6 q11EdgeS000G037082P00LogPositive
    q11EdgeS000G037082P00LogDown_exact q11EdgeS000G037082P00LogUp_exact q11EdgeS000G037082P00LogY_exact q11EdgeS000G037082P00LogH0_exact q11EdgeS000G037082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P00LogDown = N3.frac (319221206599) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G037082P00LogUp = N3.frac (1276884826397) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082P00LogY = N3.frac (44343299655) (594099113543) := rfl
  have hBridge7 : q11EdgeS000G037082P00LogH0 = N3.frac (422559837355679247771578814352864120724044526582480799321734606067865260185075474756975296069456806176154411858222013148) (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173) := rfl
  have hBridge8 : q11EdgeS000G037082P00LogP6 = N3.frac (57801096642506211821630926977428567400458210939947625545907375533946311179793325977173142272966929836648712594960188613525390625) (1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319221206599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319221206598 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594099113543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594099113542 rfl
  have hInt15 : (0 : Int) * 594099113543 ≤ (44343299655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44343299655 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G037082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44343299655 : Int) * (422559837355679247771578814352864120724044526582480799321734606067865260185075474756975296069456806176154411858222013148 : Int) * (250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 : Int) = (18737697490030947700000110357298668612764402005809559157607598391250730498551342535939943855040266849348469800579424104539113863940 : Int) * 594099113543 * 421773965438512440208484412281207706016880565725243965916925510754326825090118410901381413391792085616126460161403122173 := rfl
  have hBridge21 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0) = N3.frac (18737697490030947700000110357298668612764402005809559157607598391250730498551342535939943855040266849348469800579424104539113863940) (250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18737697490030947700000110357298668612764402005809559157607598391250730498551342535939943855040266849348469800579424104539113863940 : Int) * (250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 : Int) = (37475394980061895400000220714597337225528804011619118315215196782501460997102685071879887710080533698696939601158848209078227727880 : Int) * 1 * 250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) = N3.frac (37475394980061895400000220714597337225528804011619118315215196782501460997102685071879887710080533698696939601158848209078227727880) (250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1148591919794354210804646902624700500480839206537668580468364904894411237206493855880171733521451045999294077547540618343429446286119128038333475165960743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44343299655 : Int) * (57801096642506211821630926977428567400458210939947625545907375533946311179793325977173142272966929836648712594960188613525390625 : Int) * (1148591919794354210804646902624700500480839206537668580468364904894411237206493855880171733521451045999294077547540618343429446286119128038333475165960743 : Int) = (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375 : Int) * 594099113543 * 1933333838767326919664982541804628111405589898674757431405172994495620970899129534101735641716416083165032674251657864745506236312642402010401 := rfl
  have hBridge31 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) = N3.frac (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375) (1148591919794354210804646902624700500480839206537668580468364904894411237206493855880171733521451045999294077547540618343429446286119128038333475165960743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594099113543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44343299655 : Int) * (44343299655 : Int) * (352953756712578406012849 : Int) = (1966328224293123119025 : Int) * 594099113543 * 594099113543 := rfl
  have hBridge36 : (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) = N3.frac (1966328224293123119025) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G037082P00LogY ^ 2) = (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogY) := pow_two q11EdgeS000G037082P00LogY
  have hBridge38 : (q11EdgeS000G037082P00LogY ^ 2) = N3.frac (1966328224293123119025) (352953756712578406012849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 352953756712578406012849 - (1966328224293123119025 : Int) * 1) * (352953756712578406012849 : Int) = (350987428488285282893824 : Int) * 1 * 352953756712578406012849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2)) = N3.frac (350987428488285282893824) (352953756712578406012849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1148591919794354210804646902624700500480839206537668580468364904894411237206493855880171733521451045999294077547540618343429446286119128038333475165960743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352953756712578406012849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1142193039864239631868966729740319487167009056880604362367336627779057652286203796426888451807050784589542538600856219806911655111783918735860172815597568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350987428488285282893824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375 : Int) * 352953756712578406012849 * (1142193039864239631868966729740319487167009056880604362367336627779057652286203796426888451807050784589542538600856219806911655111783918735860172815597568 : Int) = (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375 : Int) * 1148591919794354210804646902624700500480839206537668580468364904894411237206493855880171733521451045999294077547540618343429446286119128038333475165960743 * (350987428488285282893824 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))) = N3.frac (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375) (1142193039864239631868966729740319487167009056880604362367336627779057652286203796426888451807050784589542538600856219806911655111783918735860172815597568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1142193039864239631868966729740319487167009056880604362367336627779057652286203796426888451807050784589542538600856219806911655111783918735860172815597568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (571096519932119815934483364870159743583504528440302181183668313889528826143101898213444225903525392294771269300428109903455827555891959367930086407798784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375 : Int) * (571096519932119815934483364870159743583504528440302181183668313889528826143101898213444225903525392294771269300428109903455827555891959367930086407798784 : Int) = (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375 : Int) * 1 * 1142193039864239631868966729740319487167009056880604362367336627779057652286203796426888451807050784589542538600856219806911655111783918735860172815597568 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2)))) = N3.frac (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375) (571096519932119815934483364870159743583504528440302181183668313889528826143101898213444225903525392294771269300428109903455827555891959367930086407798784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G037082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G037082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G037082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G037082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276884826397 : Int) * 274877906944 - (319221206599 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G037082P00LogUp - q11EdgeS000G037082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276884826396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319221206599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1276884826396 : Int) = (1 : Int) * 1099511627776 * (319221206599 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G037082P00LogUp - q11EdgeS000G037082P00LogDown) / q11EdgeS000G037082P00LogDown) = N3.frac (1) (1276884826396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (571096519932119815934483364870159743583504528440302181183668313889528826143101898213444225903525392294771269300428109903455827555891959367930086407798784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((37475394980061895400000220714597337225528804011619118315215196782501460997102685071879887710080533698696939601158848209078227727880 : Int) * 571096519932119815934483364870159743583504528440302181183668313889528826143101898213444225903525392294771269300428109903455827555891959367930086407798784 - (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375 : Int) * 250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939) * (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 : Int) = (6576696257817162535290353459188850384830460515331787350668087504759605362525919158727592061115496242958973721949000351066946475312965074815173923091759685 : Int) * 250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 * 571096519932119815934483364870159743583504528440302181183668313889528826143101898213444225903525392294771269300428109903455827555891959367930086407798784 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))))) = N3.frac (6576696257817162535290353459188850384830460515331787350668087504759605362525919158727592061115496242958973721949000351066946475312965074815173923091759685) (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G037082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6576696257817162535290353459188850384830460515331787350668087504759605362525919158727592061115496242958973721949000351066946475312965074815173923091759685 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368) * (20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 : Int) = (32204724989449102059603009863547399104576466455490508787314124349430676419249938179645213983919948323607787457916043342967962329217288693986203224504684971375467132047881 : Int) * 43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))))) + ((q11EdgeS000G037082P00LogK : Rat) * L2.lo)) = N3.frac (32204724989449102059603009863547399104576466455490508787314124349430676419249938179645213983919948323607787457916043342967962329217288693986203224504684971375467132047881) (20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (571096519932119815934483364870159743583504528440302181183668313889528826143101898213444225903525392294771269300428109903455827555891959367930086407798784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((37475394980061895400000220714597337225528804011619118315215196782501460997102685071879887710080533698696939601158848209078227727880 : Int) * 571096519932119815934483364870159743583504528440302181183668313889528826143101898213444225903525392294771269300428109903455827555891959367930086407798784 + (2563091348806267361005483605775538385595882832015296769587903712176396901327452034774884337628120375651874063568292286484875382435302734375 : Int) * 250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939) * (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 : Int) = (6576696257817557251358069624362445229305749948243169116624217860462121899697594323850396488728851575146968452486850739672735992325083745624068959712853435 : Int) * 250575538982536160000438379443798840582089291491471789048655151119108080037744959005414525290200107016703890967276099586051827888939 * 571096519932119815934483364870159743583504528440302181183668313889528826143101898213444225903525392294771269300428109903455827555891959367930086407798784 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))))) = N3.frac (6576696257817557251358069624362445229305749948243169116624217860462121899697594323850396488728851575146968452486850739672735992325083745624068959712853435) (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276884826396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6576696257817557251358069624362445229305749948243169116624217860462121899697594323850396488728851575146968452486850739672735992325083745624068959712853435 : Int) * 1276884826396 + (1 : Int) * 43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368) * (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 : Int) = (6576696257851996091201511733877303027237729298332858432154063697161980614156426547992843370153399289484401232292688926470188813250668761257477398917299643 : Int) * 43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 * 1276884826396 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))))) + ((q11EdgeS000G037082P00LogUp - q11EdgeS000G037082P00LogDown) / q11EdgeS000G037082P00LogDown)) = N3.frac (6576696257851996091201511733877303027237729298332858432154063697161980614156426547992843370153399289484401232292688926470188813250668761257477398917299643) (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G037082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6576696257851996091201511733877303027237729298332858432154063697161980614156426547992843370153399289484401232292688926470188813250668761257477398917299643 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368) * (20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 : Int) = (32204724989465711993455733528192593679915392399433091719785321425170623636968440371953753731283964255142696668661297614387791275049526707905764454815672119537670555217399 : Int) * 43974432034773225826955219095002300255929848689903267951142460169493719613018846162435205394571455206697387736132964462566098721803680871330616653400506368 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))))) + ((q11EdgeS000G037082P00LogUp - q11EdgeS000G037082P00LogDown) / q11EdgeS000G037082P00LogDown)) + ((q11EdgeS000G037082P00LogK : Rat) * L2.hi)) = N3.frac (32204724989465711993455733528192593679915392399433091719785321425170623636968440371953753731283964255142696668661297614387791275049526707905764454815672119537670555217399) (20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688686733278 : Int) * 20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 ≤ (32204724989449102059603009863547399104576466455490508787314124349430676419249938179645213983919948323607787457916043342967962329217288693986203224504684971375467132047881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6738890777802219607600659930729867843832100829633363590574972473058473295353591630501396177906328904436897583469422479461523932017733518605165836371832030351974681542656 rfl
  have hInt114 : (32204724989449102059603009863547399104576466455490508787314124349430676419249938179645213983919948323607787457916043342967962329217288693986203224504684971375467132047881 : Int) * 1099511627776 < ((1688686733278 : Int)+1) * 20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14229752427255509077280178031898639892340503106515884509296882389866922485695586570427866648332043520021314189512681088885500376093305104885461764012167969648025318457343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))))) + ((q11EdgeS000G037082P00LogK : Rat) * L2.lo))) = N3.frac (1688686733278) 1099511627776 := root129_rdn_cert (1688686733278 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688686733280 : Int)-1) * 20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 < (32204724989465711993455733528192593679915392399433091719785321425170623636968440371953753731283964255142696668661297614387791275049526707905764454815672119537670555217399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4033062980404374487873650995248891627486184056765498472823642632125691932091538279377095442012952954868639846320357826600649325668809162049248209228204718308064046874623 rfl
  have hInt118 : (32204724989465711993455733528192593679915392399433091719785321425170623636968440371953753731283964255142696668661297614387791275049526707905764454815672119537670555217399 : Int) * 1099511627776 ≤ (1688686733280 : Int) * 20968643205057728684880837962628507736172603936149248099871854862925395781049178200929262826238372424458211772982103568347024308111038623490627600384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16935580224653354197007186967379616108686419879383749627048212230799703848957639921552167384225419469589571926661745741746374982442229461441379391155795281691935953125376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))))) + ((q11EdgeS000G037082P00LogUp - q11EdgeS000G037082P00LogDown) / q11EdgeS000G037082P00LogDown)) + ((q11EdgeS000G037082P00LogK : Rat) * L2.hi))) = N3.frac (1688686733280) 1099511627776 := root129_rup_cert (1688686733280 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G037082P00LogPositive.lo = N3.frac (844343366639) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G037082P00LogPositive.hi = N3.frac (52771460415) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688686733278 : Int) * 549755813888 = (844343366639 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))))) + ((q11EdgeS000G037082P00LogK : Rat) * L2.lo))) = q11EdgeS000G037082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688686733280 : Int) * 34359738368 = (52771460415 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P00LogY * q11EdgeS000G037082P00LogP6) / ((1 : Rat) - (q11EdgeS000G037082P00LogY ^ 2))))) + ((q11EdgeS000G037082P00LogUp - q11EdgeS000G037082P00LogDown) / q11EdgeS000G037082P00LogDown)) + ((q11EdgeS000G037082P00LogK : Rat) * L2.hi))) = q11EdgeS000G037082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G037082P00LogValue : QI := ⟨((844343366639 : Rat) / 549755813888), ((52771460415 : Rat) / 34359738368)⟩
theorem q11EdgeS000G037082P00LogValue_exact : logI q11EdgeS000G037082P00LogArgument = q11EdgeS000G037082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082P00LogArgument q11EdgeS000G037082P00LogK q11EdgeS000G037082P00LogPositive q11EdgeS000G037082P00LogValue q11EdgeS000G037082P00LogK_exact q11EdgeS000G037082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P00LogArgument = N3.frac (7270270431089035103291994009117733346138161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (7270270431089035103291994009117733346138161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7270270431089035103291994009117733346138160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P00LogPositive.lo = N3.frac (844343366639) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G037082P00LogPositive.hi = N3.frac (52771460415) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G037082P00LogValue.lo = N3.frac (844343366639) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G037082P00LogValue.hi = N3.frac (52771460415) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844343366639 : Int) * 549755813888 = (844343366639 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G037082P00LogPositive.lo = q11EdgeS000G037082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52771460415 : Int) * 34359738368 = (52771460415 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G037082P00LogPositive.hi = q11EdgeS000G037082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082P00AtanMagnitude : Rat := ((2695085934491727770631 : Rat) / 82354336825000000000)
def q11EdgeS000G037082P00AtanReduced : Rat := ((82354336825000000000 : Rat) / 2695085934491727770631)
def q11EdgeS000G037082P00AtanRatio : Rat := ((82354336825000000000 : Rat) / 2695085934491727770631)
def q11EdgeS000G037082P00AtanDown : Rat := ((4199752491 : Rat) / 137438953472)
def q11EdgeS000G037082P00AtanUp : Rat := ((33598019929 : Rat) / 1099511627776)
def q11EdgeS000G037082P00AtanIndex : Nat := 0
theorem q11EdgeS000G037082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082P00AtanArgument = q11EdgeS000G037082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082P00AtanArgument = N3.frac (2695085934491727770631) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (2695085934491727770631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695085934491727770631 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082P00AtanMagnitude = N3.frac (2695085934491727770631) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695085934491727770631 : Int) * 82354336825000000000 = (2695085934491727770631 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082P00AtanArgument = q11EdgeS000G037082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082P00AtanMagnitude = q11EdgeS000G037082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G037082P00AtanMagnitude = N3.frac (2695085934491727770631) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (2695085934491727770631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2612731597666727770630 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (2695085934491727770631 : Int) = (82354336825000000000 : Int) * 1 * (2695085934491727770631 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082P00AtanMagnitude) = N3.frac (82354336825000000000) (2695085934491727770631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082P00AtanReduced = N3.frac (82354336825000000000) (2695085934491727770631) := rfl
  have hInt14 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 2695085934491727770631 = (82354336825000000000 : Int) * 2695085934491727770631 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082P00AtanMagnitude) = q11EdgeS000G037082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082P00AtanIndex_exact : atIdx q11EdgeS000G037082P00AtanReduced = q11EdgeS000G037082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G037082P00AtanReduced = N3.frac (82354336825000000000) (2695085934491727770631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2695085934491727770631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695085934491727770630 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 2695085934491727770631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2036251239891727770630 rfl
  have hBridge13 : q11EdgeS000G037082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082P00AtanIndex]
theorem q11EdgeS000G037082P00AtanRatio_exact : (q11EdgeS000G037082P00AtanReduced - (q11EdgeS000G037082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082P00AtanReduced * ((q11EdgeS000G037082P00AtanIndex : Rat) / 4)) = q11EdgeS000G037082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G037082P00AtanReduced = N3.frac (82354336825000000000) (2695085934491727770631) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 2695085934491727770631) * (2695085934491727770631 : Int) = (82354336825000000000 : Int) * 2695085934491727770631 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082P00AtanReduced - ((q11EdgeS000G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (2695085934491727770631) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2695085934491727770631 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082P00AtanReduced * ((q11EdgeS000G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082P00AtanReduced * ((q11EdgeS000G037082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (2695085934491727770631 : Int) = (82354336825000000000 : Int) * 2695085934491727770631 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P00AtanReduced - ((q11EdgeS000G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P00AtanReduced * ((q11EdgeS000G037082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (2695085934491727770631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082P00AtanRatio = N3.frac (82354336825000000000) (2695085934491727770631) := rfl
  have hInt35 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2695085934491727770631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 2695085934491727770631 = (82354336825000000000 : Int) * 2695085934491727770631 := rfl
  have hBridge38 : ((q11EdgeS000G037082P00AtanReduced - ((q11EdgeS000G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P00AtanReduced * ((q11EdgeS000G037082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082P00AtanDown_exact : rdn q11EdgeS000G037082P00AtanRatio = q11EdgeS000G037082P00AtanDown := by
  have hBridge1 : q11EdgeS000G037082P00AtanRatio = N3.frac (82354336825000000000) (2695085934491727770631) := rfl
  have hInt2 : 0 < (2695085934491727770631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33598019928 : Int) * 2695085934491727770631 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2143157462388648865432 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((33598019928 : Int)+1) * 2695085934491727770631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551928472103078905198 rfl
  have hBridge5 : (rdn q11EdgeS000G037082P00AtanRatio) = N3.frac (33598019928) 1099511627776 := root129_rdn_cert (33598019928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33598019928 : Int) * 137438953472 = (4199752491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082P00AtanRatio) = q11EdgeS000G037082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082P00AtanUp_exact : rup q11EdgeS000G037082P00AtanRatio = q11EdgeS000G037082P00AtanUp := by
  have hBridge1 : q11EdgeS000G037082P00AtanRatio = N3.frac (82354336825000000000) (2695085934491727770631) := rfl
  have hInt2 : 0 < (2695085934491727770631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33598019929 : Int)-1) * 2695085934491727770631 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143157462388648865431 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (33598019929 : Int) * 2695085934491727770631 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551928472103078905199 rfl
  have hBridge5 : (rup q11EdgeS000G037082P00AtanRatio) = N3.frac (33598019929) 1099511627776 := root129_rup_cert (33598019929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P00AtanUp = N3.frac (33598019929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33598019929 : Int) * 1099511627776 = (33598019929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082P00AtanRatio) = q11EdgeS000G037082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082P00AtanH0 : Rat := ((84145582547119266384254023266686209808761280207332977949876122026569045481253230799740854844465655792342855913823 : Rat) / (35 * 2 ^ 370))
def q11EdgeS000G037082P00AtanH1 : Rat := ((4453521395668450189534830275194516172749108815953040674461163632713812092956317806390053371 : Rat) / (105 * 2 ^ 296))
def q11EdgeS000G037082P00AtanH2 : Rat := ((47148462400346603574622466189524794358367627633991106805088087524623 : Rat) / (35 * 2 ^ 222))
def q11EdgeS000G037082P00AtanH3 : Rat := ((356552988218732335930134736238803102803867621 : Rat) / (7 * 2 ^ 148))
def q11EdgeS000G037082P00AtanH4 : Rat := ((18875034905217585732445 : Rat) / (9 * 2 ^ 74))
def q11EdgeS000G037082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P00AtanP1 : Rat := ((17637920985660705081 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G037082P00AtanP2 : Rat := ((311096256696410298251568580774059216561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G037082P00AtanP3 : Rat := ((5487091194546104851180848838516983376951301269961732046441 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G037082P00AtanP4 : Rat := ((96780880930518809336799966722925513060726641414459446847494177503029096666721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G037082P00AtanP5 : Rat := ((1707013530775127653913207851104483565700149813616418313517508031446580640357719094098727728309401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G037082P00AtanP6 : Rat := ((30108169777265399876128462835026592071284122368967949616846334637520153121895215125699718123991508996409593780766481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G037082P00AtanH6_exact : hsum (-q11EdgeS000G037082P00AtanDown ^ 2) 6 0 = q11EdgeS000G037082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge8 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (-17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082P00AtanH5_exact : hsum (-q11EdgeS000G037082P00AtanDown ^ 2) 5 1 = q11EdgeS000G037082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge8 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (-17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17637920985660705081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH6)) = q11EdgeS000G037082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P00AtanDown ^ 2) 5 0 q11EdgeS000G037082P00AtanH6 q11EdgeS000G037082P00AtanH5 q11EdgeS000G037082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b63d1bba4f185d1 : q11EdgeS000G037082P00AtanH4 = N3.frac (18875034905217585732445) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanH4_exact : hsum (-q11EdgeS000G037082P00AtanDown ^ 2) 4 2 = q11EdgeS000G037082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge8 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (-17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P00AtanH4 = N3.frac (18875034905217585732445) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4b63d1bba4f185d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-17637920985660705081 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-1603447362332791371 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH5) = N3.frac (-1603447362332791371) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-1603447362332791371 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18875034905217585732445 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH5)) = N3.frac (18875034905217585732445) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18875034905217585732445 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18875034905217585732445 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH5)) = q11EdgeS000G037082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P00AtanDown ^ 2) 4 1 q11EdgeS000G037082P00AtanH5 q11EdgeS000G037082P00AtanH4 q11EdgeS000G037082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78af52784dc9702f : q11EdgeS000G037082P00AtanH3 = N3.frac (356552988218732335930134736238803102803867621) (((7 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanH3_exact : hsum (-q11EdgeS000G037082P00AtanDown ^ 2) 3 3 = q11EdgeS000G037082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge8 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (-17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P00AtanH3 = N3.frac (356552988218732335930134736238803102803867621) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78af52784dc9702f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P00AtanH4 = N3.frac (18875034905217585732445) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4b63d1bba4f185d1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-17637920985660705081 : Int) * (18875034905217585732445 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (-36990708251090619205250874795811613117005 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH4) = N3.frac (-36990708251090619205250874795811613117005) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 148 : Nat) : Int) + (-36990708251090619205250874795811613117005 : Int) * 7) * (((7 * 2 ^ 148 : Nat) : Int) : Int) = (356552988218732335930134736238803102803867621 : Int) * 7 * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH4)) = N3.frac (356552988218732335930134736238803102803867621) (((7 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (356552988218732335930134736238803102803867621 : Int) * ((7 * 2 ^ 148 : Nat) : Int) = (356552988218732335930134736238803102803867621 : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH4)) = q11EdgeS000G037082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P00AtanDown ^ 2) 3 2 q11EdgeS000G037082P00AtanH4 q11EdgeS000G037082P00AtanH3 q11EdgeS000G037082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3daa280315616510 : q11EdgeS000G037082P00AtanH2 = N3.frac (47148462400346603574622466189524794358367627633991106805088087524623) (((35 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanH2_exact : hsum (-q11EdgeS000G037082P00AtanDown ^ 2) 2 4 = q11EdgeS000G037082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge8 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (-17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P00AtanH2 = N3.frac (47148462400346603574622466189524794358367627633991106805088087524623) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3daa280315616510
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P00AtanH3 = N3.frac (356552988218732335930134736238803102803867621) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78af52784dc9702f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-17637920985660705081 : Int) * (356552988218732335930134736238803102803867621 : Int) * (((7 * 2 ^ 222 : Nat) : Int) : Int) = (-6288853433403213208962042551911864099475021090979007368646082301 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH3) = N3.frac (-6288853433403213208962042551911864099475021090979007368646082301) (((7 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 222 : Nat) : Int) + (-6288853433403213208962042551911864099475021090979007368646082301 : Int) * 5) * (((35 * 2 ^ 222 : Nat) : Int) : Int) = (47148462400346603574622466189524794358367627633991106805088087524623 : Int) * 5 * ((7 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH3)) = N3.frac (47148462400346603574622466189524794358367627633991106805088087524623) (((35 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (47148462400346603574622466189524794358367627633991106805088087524623 : Int) * ((35 * 2 ^ 222 : Nat) : Int) = (47148462400346603574622466189524794358367627633991106805088087524623 : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH3)) = q11EdgeS000G037082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P00AtanDown ^ 2) 2 3 q11EdgeS000G037082P00AtanH3 q11EdgeS000G037082P00AtanH2 q11EdgeS000G037082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6409bd16a939f9d1 : q11EdgeS000G037082P00AtanH1 = N3.frac (4453521395668450189534830275194516172749108815953040674461163632713812092956317806390053371) (((105 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanH1_exact : hsum (-q11EdgeS000G037082P00AtanDown ^ 2) 1 5 = q11EdgeS000G037082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge8 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (-17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P00AtanH1 = N3.frac (4453521395668450189534830275194516172749108815953040674461163632713812092956317806390053371) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6409bd16a939f9d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P00AtanH2 = N3.frac (47148462400346603574622466189524794358367627633991106805088087524623) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3daa280315616510
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-17637920985660705081 : Int) * (47148462400346603574622466189524794358367627633991106805088087524623 : Int) * (((35 * 2 ^ 296 : Nat) : Int) : Int) = (-831600854412708059131556066999518183659431730398291268464533416299000091993746128709463 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH2) = N3.frac (-831600854412708059131556066999518183659431730398291268464533416299000091993746128709463) (((35 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 296 : Nat) : Int) + (-831600854412708059131556066999518183659431730398291268464533416299000091993746128709463 : Int) * 3) * (((105 * 2 ^ 296 : Nat) : Int) : Int) = (4453521395668450189534830275194516172749108815953040674461163632713812092956317806390053371 : Int) * 3 * ((35 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH2)) = N3.frac (4453521395668450189534830275194516172749108815953040674461163632713812092956317806390053371) (((105 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (4453521395668450189534830275194516172749108815953040674461163632713812092956317806390053371 : Int) * ((105 * 2 ^ 296 : Nat) : Int) = (4453521395668450189534830275194516172749108815953040674461163632713812092956317806390053371 : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH2)) = q11EdgeS000G037082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P00AtanDown ^ 2) 1 4 q11EdgeS000G037082P00AtanH2 q11EdgeS000G037082P00AtanH1 q11EdgeS000G037082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e07b96275775d7de : q11EdgeS000G037082P00AtanH0 = N3.frac (84145582547119266384254023266686209808761280207332977949876122026569045481253230799740854844465655792342855913823) (((35 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanH0_exact : hsum (-q11EdgeS000G037082P00AtanDown ^ 2) 0 6 = q11EdgeS000G037082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge8 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (-17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P00AtanH0 = N3.frac (84145582547119266384254023266686209808761280207332977949876122026569045481253230799740854844465655792342855913823) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e07b96275775d7de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P00AtanH1 = N3.frac (4453521395668450189534830275194516172749108815953040674461163632713812092956317806390053371) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6409bd16a939f9d1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-17637920985660705081 : Int) * (4453521395668450189534830275194516172749108815953040674461163632713812092956317806390053371 : Int) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (-26183619494916503304961322243629252383182345541206216273186393145325978854335813998117257644454524321693626017 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH1) = N3.frac (-26183619494916503304961322243629252383182345541206216273186393145325978854335813998117257644454524321693626017) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 370 : Nat) : Int) + (-26183619494916503304961322243629252383182345541206216273186393145325978854335813998117257644454524321693626017 : Int) * 1) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (84145582547119266384254023266686209808761280207332977949876122026569045481253230799740854844465655792342855913823 : Int) * 1 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH1)) = N3.frac (84145582547119266384254023266686209808761280207332977949876122026569045481253230799740854844465655792342855913823) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (84145582547119266384254023266686209808761280207332977949876122026569045481253230799740854844465655792342855913823 : Int) * ((35 * 2 ^ 370 : Nat) : Int) = (84145582547119266384254023266686209808761280207332977949876122026569045481253230799740854844465655792342855913823 : Int) * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P00AtanDown ^ 2)) * q11EdgeS000G037082P00AtanH1)) = q11EdgeS000G037082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P00AtanDown ^ 2) 0 5 q11EdgeS000G037082P00AtanH1 q11EdgeS000G037082P00AtanH0 q11EdgeS000G037082P00AtanH1_exact hBridge33
theorem q11EdgeS000G037082P00AtanP0_exact : (q11EdgeS000G037082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a77bb13db185f688 : q11EdgeS000G037082P00AtanP1 = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanP1_exact : (q11EdgeS000G037082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G037082P00AtanP1 = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a77bb13db185f688
  have hBridge2 : q11EdgeS000G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge10 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17637920985660705081 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P00AtanP0 * (q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17637920985660705081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (17637920985660705081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P00AtanP0 * (q11EdgeS000G037082P00AtanDown ^ 2)) = q11EdgeS000G037082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00AtanDown ^ 2) 0 q11EdgeS000G037082P00AtanP0 q11EdgeS000G037082P00AtanP1 q11EdgeS000G037082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2d72402799d04ec7 : q11EdgeS000G037082P00AtanP2 = N3.frac (311096256696410298251568580774059216561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanP2_exact : (q11EdgeS000G037082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G037082P00AtanP2 = N3.frac (311096256696410298251568580774059216561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2d72402799d04ec7
  have hBridge2 : q11EdgeS000G037082P00AtanP1 = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a77bb13db185f688
  have hBridge3 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge10 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17637920985660705081 : Int) * (17637920985660705081 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (311096256696410298251568580774059216561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P00AtanP1 * (q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (311096256696410298251568580774059216561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311096256696410298251568580774059216561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (311096256696410298251568580774059216561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P00AtanP1 * (q11EdgeS000G037082P00AtanDown ^ 2)) = q11EdgeS000G037082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00AtanDown ^ 2) 1 q11EdgeS000G037082P00AtanP1 q11EdgeS000G037082P00AtanP2 q11EdgeS000G037082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_924a7a6dcb9dc432 : q11EdgeS000G037082P00AtanP3 = N3.frac (5487091194546104851180848838516983376951301269961732046441) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanP3_exact : (q11EdgeS000G037082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G037082P00AtanP3 = N3.frac (5487091194546104851180848838516983376951301269961732046441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_924a7a6dcb9dc432
  have hBridge2 : q11EdgeS000G037082P00AtanP2 = N3.frac (311096256696410298251568580774059216561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2d72402799d04ec7
  have hBridge3 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge10 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311096256696410298251568580774059216561 : Int) * (17637920985660705081 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5487091194546104851180848838516983376951301269961732046441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P00AtanP2 * (q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (5487091194546104851180848838516983376951301269961732046441) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5487091194546104851180848838516983376951301269961732046441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5487091194546104851180848838516983376951301269961732046441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P00AtanP2 * (q11EdgeS000G037082P00AtanDown ^ 2)) = q11EdgeS000G037082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00AtanDown ^ 2) 2 q11EdgeS000G037082P00AtanP2 q11EdgeS000G037082P00AtanP3 q11EdgeS000G037082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cad24b6c9cb0932c : q11EdgeS000G037082P00AtanP4 = N3.frac (96780880930518809336799966722925513060726641414459446847494177503029096666721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanP4_exact : (q11EdgeS000G037082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G037082P00AtanP4 = N3.frac (96780880930518809336799966722925513060726641414459446847494177503029096666721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cad24b6c9cb0932c
  have hBridge2 : q11EdgeS000G037082P00AtanP3 = N3.frac (5487091194546104851180848838516983376951301269961732046441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_924a7a6dcb9dc432
  have hBridge3 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge10 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5487091194546104851180848838516983376951301269961732046441 : Int) * (17637920985660705081 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (96780880930518809336799966722925513060726641414459446847494177503029096666721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P00AtanP3 * (q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (96780880930518809336799966722925513060726641414459446847494177503029096666721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96780880930518809336799966722925513060726641414459446847494177503029096666721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (96780880930518809336799966722925513060726641414459446847494177503029096666721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P00AtanP3 * (q11EdgeS000G037082P00AtanDown ^ 2)) = q11EdgeS000G037082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00AtanDown ^ 2) 3 q11EdgeS000G037082P00AtanP3 q11EdgeS000G037082P00AtanP4 q11EdgeS000G037082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_682fa1112c239573 : q11EdgeS000G037082P00AtanP5 = N3.frac (1707013530775127653913207851104483565700149813616418313517508031446580640357719094098727728309401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanP5_exact : (q11EdgeS000G037082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G037082P00AtanP5 = N3.frac (1707013530775127653913207851104483565700149813616418313517508031446580640357719094098727728309401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_682fa1112c239573
  have hBridge2 : q11EdgeS000G037082P00AtanP4 = N3.frac (96780880930518809336799966722925513060726641414459446847494177503029096666721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cad24b6c9cb0932c
  have hBridge3 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge10 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96780880930518809336799966722925513060726641414459446847494177503029096666721 : Int) * (17637920985660705081 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1707013530775127653913207851104483565700149813616418313517508031446580640357719094098727728309401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P00AtanP4 * (q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (1707013530775127653913207851104483565700149813616418313517508031446580640357719094098727728309401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1707013530775127653913207851104483565700149813616418313517508031446580640357719094098727728309401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1707013530775127653913207851104483565700149813616418313517508031446580640357719094098727728309401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P00AtanP4 * (q11EdgeS000G037082P00AtanDown ^ 2)) = q11EdgeS000G037082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00AtanDown ^ 2) 4 q11EdgeS000G037082P00AtanP4 q11EdgeS000G037082P00AtanP5 q11EdgeS000G037082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5721f03cf07de302 : q11EdgeS000G037082P00AtanP6 = N3.frac (30108169777265399876128462835026592071284122368967949616846334637520153121895215125699718123991508996409593780766481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanP6_exact : (q11EdgeS000G037082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G037082P00AtanP6 = N3.frac (30108169777265399876128462835026592071284122368967949616846334637520153121895215125699718123991508996409593780766481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_5721f03cf07de302
  have hBridge2 : q11EdgeS000G037082P00AtanP5 = N3.frac (1707013530775127653913207851104483565700149813616418313517508031446580640357719094098727728309401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_682fa1112c239573
  have hBridge3 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4199752491 : Int) * (4199752491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17637920985660705081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P00AtanDown ^ 2) = (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanDown) := pow_two q11EdgeS000G037082P00AtanDown
  have hBridge10 : (q11EdgeS000G037082P00AtanDown ^ 2) = N3.frac (17637920985660705081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1707013530775127653913207851104483565700149813616418313517508031446580640357719094098727728309401 : Int) * (17637920985660705081 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (30108169777265399876128462835026592071284122368967949616846334637520153121895215125699718123991508996409593780766481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P00AtanP5 * (q11EdgeS000G037082P00AtanDown ^ 2)) = N3.frac (30108169777265399876128462835026592071284122368967949616846334637520153121895215125699718123991508996409593780766481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30108169777265399876128462835026592071284122368967949616846334637520153121895215125699718123991508996409593780766481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (30108169777265399876128462835026592071284122368967949616846334637520153121895215125699718123991508996409593780766481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P00AtanP5 * (q11EdgeS000G037082P00AtanDown ^ 2)) = q11EdgeS000G037082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P00AtanDown ^ 2) 5 q11EdgeS000G037082P00AtanP5 q11EdgeS000G037082P00AtanP6 q11EdgeS000G037082P00AtanP5_exact hBridge19
def q11EdgeS000G037082P00AtanSeries : QI := ⟨((86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Rat) / (455 * 2 ^ 481)), ((86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G037082P00AtanShifted : QI := ⟨((86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Rat) / (455 * 2 ^ 481)), ((86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G037082P00AtanPositive : QI := ⟨((83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211 : Rat) / (8678436279296875 * 2 ^ 481)), ((83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277 : Rat) / (8678436279296875 * 2 ^ 481))⟩
def q11EdgeS000G037082P00AtanValue : QI := ⟨((423380314427 : Rat) / 274877906944), ((846760628855 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f3f12eb67cdf2eaf : q11EdgeS000G037082P00AtanSeries.lo = N3.frac (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a73c5a1a435a7668 : q11EdgeS000G037082P00AtanSeries.hi = N3.frac (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanSeries_exact : atser q11EdgeS000G037082P00AtanRatio = q11EdgeS000G037082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082P00AtanRatio q11EdgeS000G037082P00AtanDown q11EdgeS000G037082P00AtanUp q11EdgeS000G037082P00AtanH0 q11EdgeS000G037082P00AtanP6 q11EdgeS000G037082P00AtanSeries
    q11EdgeS000G037082P00AtanDown_exact q11EdgeS000G037082P00AtanUp_exact q11EdgeS000G037082P00AtanH0_exact q11EdgeS000G037082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P00AtanDown = N3.frac (4199752491) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G037082P00AtanUp = N3.frac (33598019929) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082P00AtanH0 = N3.frac (84145582547119266384254023266686209808761280207332977949876122026569045481253230799740854844465655792342855913823) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e07b96275775d7de
  have hBridge7 : q11EdgeS000G037082P00AtanP6 = N3.frac (30108169777265399876128462835026592071284122368967949616846334637520153121895215125699718123991508996409593780766481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_5721f03cf07de302
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4199752491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4199752491 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (4199752491 : Int) * (84145582547119266384254023266686209808761280207332977949876122026569045481253230799740854844465655792342855913823 : Int) * (((35 * 2 ^ 407 : Nat) : Int) : Int) = (353390619908910263871363397391037366959693820175095670611440316622503316943385549853009577287514055477840487850132225583093 : Int) * 137438953472 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanH0) = N3.frac (353390619908910263871363397391037366959693820175095670611440316622503316943385549853009577287514055477840487850132225583093) (((35 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4199752491 : Int) * (30108169777265399876128462835026592071284122368967949616846334637520153121895215125699718123991508996409593780766481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (126446861021521278297881603227403852102616342487821967502512889458144845136380856365138269309231186770520101537072136469054171 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanP6) = N3.frac (126446861021521278297881603227403852102616342487821967502512889458144845136380856365138269309231186770520101537072136469054171) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (126446861021521278297881603227403852102616342487821967502512889458144845136380856365138269309231186770520101537072136469054171 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (126446861021521278297881603227403852102616342487821967502512889458144845136380856365138269309231186770520101537072136469054171 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanP6) / (13 : Rat)) = N3.frac (126446861021521278297881603227403852102616342487821967502512889458144845136380856365138269309231186770520101537072136469054171) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((353390619908910263871363397391037366959693820175095670611440316622503316943385549853009577287514055477840487850132225583093 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (126446861021521278297881603227403852102616342487821967502512889458144845136380856365138269309231186770520101537072136469054171 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanH0) - ((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanP6) / (13 : Rat))) = N3.frac (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((353390619908910263871363397391037366959693820175095670611440316622503316943385549853009577287514055477840487850132225583093 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (126446861021521278297881603227403852102616342487821967502512889458144845136380856365138269309231186770520101537072136469054171 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (86779680978554937594304548925672240044213523377553080764982925100594561566525208464279043109218889024691453949303479831124105395247856266278265841 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanH0) + ((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanP6) / (13 : Rat))) = N3.frac (86779680978554937594304548925672240044213523377553080764982925100594561566525208464279043109218889024691453949303479831124105395247856266278265841) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33598019929 : Int) * 137438953472 - (4199752491 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G037082P00AtanUp - q11EdgeS000G037082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((86779680978554937594304548925672240044213523377553080764982925100594561566525208464279043109218889024691453949303479831124105395247856266278265841 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 481 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanH0) + ((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P00AtanUp - q11EdgeS000G037082P00AtanDown)) = N3.frac (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082P00AtanSeries.lo = N3.frac (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f3f12eb67cdf2eaf
  have hBridge52 : q11EdgeS000G037082P00AtanSeries.hi = N3.frac (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a73c5a1a435a7668
  have hInt53 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanH0) - ((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanP6) / (13 : Rat))) = q11EdgeS000G037082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanH0) + ((q11EdgeS000G037082P00AtanDown * q11EdgeS000G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P00AtanUp - q11EdgeS000G037082P00AtanDown)) = q11EdgeS000G037082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_170cf796d93fb17c : q11EdgeS000G037082P00AtanShifted.lo = N3.frac (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaf355773eb5b0ca : q11EdgeS000G037082P00AtanShifted.hi = N3.frac (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanShifted_exact : atanS q11EdgeS000G037082P00AtanReduced = q11EdgeS000G037082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082P00AtanReduced q11EdgeS000G037082P00AtanRatio q11EdgeS000G037082P00AtanIndex q11EdgeS000G037082P00AtanSeries q11EdgeS000G037082P00AtanShifted
    q11EdgeS000G037082P00AtanIndex_exact q11EdgeS000G037082P00AtanRatio_exact q11EdgeS000G037082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P00AtanSeries.lo = N3.frac (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f3f12eb67cdf2eaf
  have hBridge5 : q11EdgeS000G037082P00AtanSeries.hi = N3.frac (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a73c5a1a435a7668
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082P00AtanSeries.lo) = N3.frac (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082P00AtanSeries.hi) = N3.frac (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082P00AtanShifted.lo = N3.frac (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_170cf796d93fb17c
  have hBridge17 : q11EdgeS000G037082P00AtanShifted.hi = N3.frac (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eaf355773eb5b0ca
  have hInt18 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082P00AtanSeries.lo) = q11EdgeS000G037082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082P00AtanSeries.hi) = q11EdgeS000G037082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e5b2cee2695d7d23 : q11EdgeS000G037082P00AtanPositive.lo = N3.frac (83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c860daa8367b7a17 : q11EdgeS000G037082P00AtanPositive.hi = N3.frac (83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P00AtanPositive_exact : atanP q11EdgeS000G037082P00AtanMagnitude = q11EdgeS000G037082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082P00AtanMagnitude q11EdgeS000G037082P00AtanReduced q11EdgeS000G037082P00AtanShifted q11EdgeS000G037082P00AtanPositive
    q11EdgeS000G037082P00AtanReduced_exact q11EdgeS000G037082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P00AtanMagnitude = N3.frac (2695085934491727770631) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (2695085934491727770631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2612731597666727770630 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082P00AtanShifted.lo = N3.frac (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_170cf796d93fb17c
  have hBridge24 : q11EdgeS000G037082P00AtanShifted.hi = N3.frac (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eaf355773eb5b0ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (86779680981138622122074089044421789517565414495763290289301126018001421258925137183744637289792458775275535373757752857146379699620967545504982001 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211 : Int) * 100000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P00AtanShifted.hi) = N3.frac (83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (86779680978554937585453268654165750563361811151634811117799781126447023841349306202208903949672229079131775097657296757187698287652806713444473871 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277 : Int) * 200000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P00AtanShifted.lo) = N3.frac (83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082P00AtanPositive.lo = N3.frac (83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5b2cee2695d7d23
  have hBridge46 : q11EdgeS000G037082P00AtanPositive.hi = N3.frac (83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c860daa8367b7a17
  have hInt47 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P00AtanShifted.hi) = q11EdgeS000G037082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P00AtanShifted.lo) = q11EdgeS000G037082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082P00AtanValue_exact : atanI q11EdgeS000G037082P00AtanArgument = q11EdgeS000G037082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082P00AtanArgument q11EdgeS000G037082P00AtanMagnitude q11EdgeS000G037082P00AtanPositive q11EdgeS000G037082P00AtanValue
    q11EdgeS000G037082P00AtanMagnitude_exact q11EdgeS000G037082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P00AtanArgument = N3.frac (2695085934491727770631) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (2695085934491727770631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695085934491727770631 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P00AtanPositive.lo = N3.frac (83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5b2cee2695d7d23
  have hBridge10 : q11EdgeS000G037082P00AtanPositive.hi = N3.frac (83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c860daa8367b7a17
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1693521257708 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) ≤ (83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48548636717852458283604973608227429844194269539721187634878054979320371278312838202393647328846250800356617745152226441803852705245290165561846236302705988468736 rfl
  have hInt13 : (83456509990525944009289138068384586913900670602463381697466570172162301633530561566761598624312257626163881250200040995275755643547167772469888298485154742808211 : Int) * 1099511627776 < ((1693521257708 : Int)+1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5635155029957007707553578163161221779173503703708449268538251197038581860534259467388582166922824474214658105534419577842937949283372318201353763697294011531263 rfl
  have hBridge14 : (rdn q11EdgeS000G037082P00AtanPositive.lo) = N3.frac (1693521257708) 1099511627776 := root129_rdn_cert (1693521257708 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1693521257710 : Int)-1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) < (83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48548637201355804841657658056898992235595302662729861341511521176580823582110178462435001804727545432888857304601755082483552765328985485931817004155601999101951 rfl
  have hInt17 : (83456509990575223881245482220724404029817683212702170032554488767298562927971498516450150999185422056165925032339615896260250691089178288946229477748093465383277 : Int) * 1099511627776 ≤ (1693521257710 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5635154546453661149500893714489659387772470580699775561904784999778129556736919207347227691041529841682418546084890937163237889199676997831382995844398000898048 rfl
  have hBridge18 : (rup q11EdgeS000G037082P00AtanPositive.hi) = N3.frac (1693521257710) 1099511627776 := root129_rup_cert (1693521257710 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082P00AtanValue.lo = N3.frac (423380314427) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G037082P00AtanValue.hi = N3.frac (846760628855) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693521257708 : Int) * 274877906944 = (423380314427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082P00AtanPositive.lo) = q11EdgeS000G037082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693521257710 : Int) * 549755813888 = (846760628855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082P00AtanPositive.hi) = q11EdgeS000G037082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082P00 : EV := ⟨⟨((-109555633211 : Rat) / 274877906944), ((-438222532841 : Rat) / 1099511627776)⟩, ⟨((844343366639 : Rat) / 1099511627776), ((52771460415 : Rat) / 68719476736)⟩, ⟨((423380314427 : Rat) / 274877906944), ((846760628855 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G037082P00AtU_exact : edge q11EdgeS000G037082P00U q11EdgeS000G037082Y = q11EdgeS000G037082P00 := by
  refine q11Edge082_exact q11EdgeS000G037082P00U q11EdgeS000G037082Y q11EdgeS000G037082P00LogArgument q11EdgeS000G037082P00AtanArgument q11EdgeS000G037082P00LogValue q11EdgeS000G037082P00AtanValue q11EdgeS000G037082P00
    q11EdgeS000G037082P00LogArgument_exact q11EdgeS000G037082P00AtanArgument_exact q11EdgeS000G037082P00LogValue_exact q11EdgeS000G037082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P00U = N3.frac (2695085934491727770631) (1251034646447456845000) := rfl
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
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (2695085934491727770631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695085934491727770631 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082P00LogValue.lo = N3.frac (844343366639) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G037082P00LogValue.hi = N3.frac (52771460415) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844343366639 : Int) * (1099511627776 : Int) = (844343366639 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.lo) = N3.frac (844343366639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (52771460415 : Int) * (68719476736 : Int) = (52771460415 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.hi) = N3.frac (52771460415) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082P00AtanValue.lo = N3.frac (423380314427) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G037082P00AtanValue.hi = N3.frac (846760628855) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844343366639 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255168261137 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.lo) - (1 : Rat)) = N3.frac (-255168261137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695085934491727770631 : Int) * (-255168261137 : Int) * (1375527140519615931301463326720000 : Int) = (-687700391519040867142685847267447 : Int) * 1251034646447456845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.lo) - (1 : Rat))) = N3.frac (-687700391519040867142685847267447) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074630578530949946329268224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (423380314427 : Int) * (1074630578530949946329268224 : Int) = (108960015685611140232109375 : Int) * 250206929289491369 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082P00AtanValue.lo) = N3.frac (108960015685611140232109375) (1074630578530949946329268224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074630578530949946329268224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-687700391519040867142685847267447 : Int) * 1074630578530949946329268224 + (108960015685611140232109375 : Int) * 1375527140519615931301463326720000) * (1375527140519615931301463326720000 : Int) = (-548231571441458607645585847267447 : Int) * 1375527140519615931301463326720000 * 1074630578530949946329268224 := rfl
  have hBridge57 : ((q11EdgeS000G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P00AtanValue.lo)) = N3.frac (-548231571441458607645585847267447) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((52771460415 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-15948016321 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.hi) - (1 : Rat)) = N3.frac (-15948016321) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85970446282475995706341457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695085934491727770631 : Int) * (-15948016321 : Int) * (85970446282475995706341457920000 : Int) = (-42981274469771611325512132468551 : Int) * 1251034646447456845000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.hi) - (1 : Rat))) = N3.frac (-42981274469771611325512132468551) (85970446282475995706341457920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (846760628855 : Int) * (2149261157061899892658536448 : Int) = (217920031371479637766796875 : Int) * 250206929289491369 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082P00AtanValue.hi) = N3.frac (217920031371479637766796875) (2149261157061899892658536448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85970446282475995706341457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85970446282475995706341457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-42981274469771611325512132468551 : Int) * 2149261157061899892658536448 + (217920031371479637766796875 : Int) * 85970446282475995706341457920000) * (85970446282475995706341457920000 : Int) = (-34264473214912425814840257468551 : Int) * 85970446282475995706341457920000 * 2149261157061899892658536448 := rfl
  have hBridge77 : ((q11EdgeS000G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P00AtanValue.hi)) = N3.frac (-34264473214912425814840257468551) (85970446282475995706341457920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375527140519615931301463326720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-438222532844 : Int) * 1375527140519615931301463326720000 ≤ (-548231571441458607645585847267447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378207296896546528637930205872128 rfl
  have hInt80 : (-548231571441458607645585847267447 : Int) * 1099511627776 < ((-438222532844 : Int)+1) * 1375527140519615931301463326720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997319843623069402663533120847871 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P00AtanValue.lo))) = N3.frac (-438222532844) 1099511627776 := root129_rdn_cert (-438222532844 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85970446282475995706341457920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-438222532841 : Int)-1) * 85970446282475995706341457920000 < (-34264473214912425814840257468551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48220652535015864351909870567423 rfl
  have hInt84 : (-34264473214912425814840257468551 : Int) * 1099511627776 ≤ (-438222532841 : Int) * 85970446282475995706341457920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37749793747460131354431587352576 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P00AtanValue.hi))) = N3.frac (-438222532841) 1099511627776 := root129_rup_cert (-438222532841 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082P00.g.lo = N3.frac (-109555633211) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-438222532844 : Int) * 274877906944 = (-109555633211 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P00AtanValue.lo))) = q11EdgeS000G037082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082P00.g.hi = N3.frac (-438222532841) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-438222532841 : Int) * 1099511627776 = (-438222532841 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P00AtanValue.hi))) = q11EdgeS000G037082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082P00.l.lo = N3.frac (844343366639) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844343366639 : Int) * 1099511627776 = (844343366639 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.lo) = q11EdgeS000G037082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082P00.l.hi = N3.frac (52771460415) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (52771460415 : Int) * 68719476736 = (52771460415 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P00LogValue.hi) = q11EdgeS000G037082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082P00.a.lo = N3.frac (423380314427) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423380314427 : Int) * 274877906944 = (423380314427 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G037082P00AtanValue.lo = q11EdgeS000G037082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082P00.a.hi = N3.frac (846760628855) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846760628855 : Int) * 549755813888 = (846760628855 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G037082P00AtanValue.hi = q11EdgeS000G037082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082P00_exact : edge (q11EdgeS000G037082X - pinnedEdge 0) q11EdgeS000G037082Y = q11EdgeS000G037082P00 := by
  rw [q11EdgeS000G037082P00U_exact]
  exact q11EdgeS000G037082P00AtU_exact

end Li2Lean.P0.Q11Data
end
