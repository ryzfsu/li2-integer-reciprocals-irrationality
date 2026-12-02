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
def q11EdgeS000G037082P02U : Rat := ((2382327272879863559381 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082P02LogArgument : Rat := ((5682265471901093442159480360390602513103161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082P02AtanArgument : Rat := ((2382327272879863559381 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082P02U_exact : q11EdgeS000G037082X - pinnedEdge 2 = q11EdgeS000G037082P02U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 32 - (16 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (2382327272879863559381 : Int) * 1251034646447456845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G037082X - pinnedEdge 2) = N3.frac (2382327272879863559381) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082P02U = N3.frac (2382327272879863559381) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382327272879863559381 : Int) * 1251034646447456845000 = (2382327272879863559381 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X - pinnedEdge 2) = q11EdgeS000G037082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082P02LogArgument_exact : q11EdgeS000G037082P02U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082P02LogArgument := by
  have hBridge1 : q11EdgeS000G037082P02U = N3.frac (2382327272879863559381) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382327272879863559381 : Int) * (2382327272879863559381 : Int) * (1565087686611913347569921368137354025000000 : Int) = (5675483235107207891078855360390602513103161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082P02U * q11EdgeS000G037082P02U) = N3.frac (5675483235107207891078855360390602513103161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02U ^ 2) = (q11EdgeS000G037082P02U * q11EdgeS000G037082P02U) := pow_two q11EdgeS000G037082P02U
  have hBridge8 : (q11EdgeS000G037082P02U ^ 2) = N3.frac (5675483235107207891078855360390602513103161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5675483235107207891078855360390602513103161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (5682265471901093442159480360390602513103161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082P02U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (5682265471901093442159480360390602513103161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082P02LogArgument = N3.frac (5682265471901093442159480360390602513103161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5682265471901093442159480360390602513103161 : Int) * 1565087686611913347569921368137354025000000 = (5682265471901093442159480360390602513103161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082P02U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082P02AtanArgument_exact : q11EdgeS000G037082P02U / q11EdgeS000G037082Y = q11EdgeS000G037082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G037082P02U = N3.frac (2382327272879863559381) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382327272879863559381 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (2382327272879863559381 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082P02U / q11EdgeS000G037082Y) = N3.frac (2382327272879863559381) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082P02AtanArgument = N3.frac (2382327272879863559381) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382327272879863559381 : Int) * 82354336825000000000 = (2382327272879863559381 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082P02U / q11EdgeS000G037082Y) = q11EdgeS000G037082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082P02LogK : Int := 2
def q11EdgeS000G037082P02LogDown : Rat := ((997981936077 : Rat) / 1099511627776)
def q11EdgeS000G037082P02LogUp : Rat := ((498990968039 : Rat) / 549755813888)
def q11EdgeS000G037082P02LogY : Rat := ((-101529691699 : Rat) / 2097493563853)
theorem q11EdgeS000G037082P02LogK_exact : logRed q11EdgeS000G037082P02LogArgument = q11EdgeS000G037082P02LogK := by
  have hBridge1 : q11EdgeS000G037082P02LogArgument = N3.frac (5682265471901093442159480360390602513103161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-252679029762967938667952294432760989853559 : Int) * 5682265471901093442159480360390602513103161 + (917385868266438326190578979834591410382402 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082P02LogArgument.num = (5682265471901093442159480360390602513103161 : Int) ∧ q11EdgeS000G037082P02LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (-252679029762967938667952294432760989853559) (917385868266438326190578979834591410382402) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5682265471901093442159480360390602513103161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5682265471901093442159480360390602513103161 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5682265471901093442159480360390602513103161 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5682265471901093442159480360390602513103161 : Int) * 1 * (6260350746447653390279685472549416100000000 : Int) = (5682265471901093442159480360390602513103161 : Int) * 1565087686611913347569921368137354025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082P02LogArgument / pow2z (2 : Int)) = N3.frac (5682265471901093442159480360390602513103161) (6260350746447653390279685472549416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (5682265471901093442159480360390602513103161 : Int) * 3 ≤ (4 : Int) * 6260350746447653390279685472549416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7994606570087333234640300809025856860690517 rfl
  have hBridge42 : (q11EdgeS000G037082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6260350746447653390279685472549416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6260350746447653390279685472549416099999999 rfl
  have hInt45 : (2 : Int) * 6260350746447653390279685472549416100000000 ≤ (5682265471901093442159480360390602513103161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4526094922807973545919070136072975339309483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G037082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G037082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5682265471901093442159480360390602513103161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G037082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G037082P02LogDown_exact : rdn (q11EdgeS000G037082P02LogArgument / pow2z q11EdgeS000G037082P02LogK) = q11EdgeS000G037082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P02LogArgument = N3.frac (5682265471901093442159480360390602513103161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6260350746447653390279685472549416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5682265471901093442159480360390602513103161 : Int) * 1 * (6260350746447653390279685472549416100000000 : Int) = (5682265471901093442159480360390602513103161 : Int) * 1565087686611913347569921368137354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P02LogArgument / pow2z q11EdgeS000G037082P02LogK) = N3.frac (5682265471901093442159480360390602513103161) (6260350746447653390279685472549416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6260350746447653390279685472549416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997981936077 : Int) * 6260350746447653390279685472549416100000000 ≤ (5682265471901093442159480360390602513103161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4410779298295755225897567821578280420999936 rfl
  have hInt18 : (5682265471901093442159480360390602513103161 : Int) * 1099511627776 < ((997981936077 : Int)+1) * 6260350746447653390279685472549416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849571448151898164382117650971135679000063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082P02LogArgument / pow2z q11EdgeS000G037082P02LogK)) = N3.frac (997981936077) 1099511627776 := root129_rdn_cert (997981936077 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P02LogDown = N3.frac (997981936077) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997981936077 : Int) * 1099511627776 = (997981936077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082P02LogArgument / pow2z q11EdgeS000G037082P02LogK)) = q11EdgeS000G037082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P02LogUp_exact : rup (q11EdgeS000G037082P02LogArgument / pow2z q11EdgeS000G037082P02LogK) = q11EdgeS000G037082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P02LogArgument = N3.frac (5682265471901093442159480360390602513103161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6260350746447653390279685472549416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5682265471901093442159480360390602513103161 : Int) * 1 * (6260350746447653390279685472549416100000000 : Int) = (5682265471901093442159480360390602513103161 : Int) * 1565087686611913347569921368137354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P02LogArgument / pow2z q11EdgeS000G037082P02LogK) = N3.frac (5682265471901093442159480360390602513103161) (6260350746447653390279685472549416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6260350746447653390279685472549416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997981936078 : Int)-1) * 6260350746447653390279685472549416100000000 < (5682265471901093442159480360390602513103161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4410779298295755225897567821578280420999935 rfl
  have hInt18 : (5682265471901093442159480360390602513103161 : Int) * 1099511627776 ≤ (997981936078 : Int) * 6260350746447653390279685472549416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1849571448151898164382117650971135679000064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082P02LogArgument / pow2z q11EdgeS000G037082P02LogK)) = N3.frac (997981936078) 1099511627776 := root129_rup_cert (997981936078 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P02LogUp = N3.frac (498990968039) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997981936078 : Int) * 549755813888 = (498990968039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082P02LogArgument / pow2z q11EdgeS000G037082P02LogK)) = q11EdgeS000G037082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P02LogY_exact : logCoordinate q11EdgeS000G037082P02LogDown = q11EdgeS000G037082P02LogY := by
  have hBridge1 : q11EdgeS000G037082P02LogDown = N3.frac (997981936077) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997981936077 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101529691699 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082P02LogDown - (1 : Rat)) = N3.frac (-101529691699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997981936077 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097493563853 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082P02LogDown + (1 : Rat)) = N3.frac (2097493563853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101529691699 : Int) * 1099511627776 * (2097493563853 : Int) = (-101529691699 : Int) * 1099511627776 * (2097493563853 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082P02LogDown - (1 : Rat)) / (q11EdgeS000G037082P02LogDown + (1 : Rat))) = N3.frac (-101529691699) (2097493563853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082P02LogDown = ((q11EdgeS000G037082P02LogDown - (1 : Rat)) / (q11EdgeS000G037082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082P02LogDown = N3.frac (-101529691699) (2097493563853) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt23 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101529691699 : Int) * 2097493563853 = (-101529691699 : Int) * 2097493563853 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082P02LogDown = q11EdgeS000G037082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082P02LogH0 : Rat := ((5715433109713027464381993981961332548114970310642191189471930526507647013912054656937281512453785767554029850914734847728241612 : Rat) / 5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785)
def q11EdgeS000G037082P02LogH1 : Rat := ((433309510797080693672651809651491149180556036603763188197238578681540302360743359709988957415038978627 : Rat) / 1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865)
def q11EdgeS000G037082P02LogH2 : Rat := ((59110497840963706195560919351047249581847945457409461289476381869405258597472 : Rat) / 295057773004804582806122342263556306560007587513813695296958941264728701497985)
def q11EdgeS000G037082P02LogH3 : Rat := ((1919685075565757948759025965780890175940215174964575 : Rat) / 13413304448596219887641672217454491729619773729190533)
def q11EdgeS000G037082P02LogH4 : Rat := ((48487046259120794775821108 : Rat) / 435548445790071139832355291)
def q11EdgeS000G037082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P02LogP1 : Rat := ((10308278296493989506601 : Rat) / 4399479250404758988205609)
def q11EdgeS000G037082P02LogP2 : Rat := ((106260601437969026234937699696423899422573201 : Rat) / 19355417674742020039886972896759728325569659060881)
def q11EdgeS000G037082P02LogP3 : Rat := ((1095363851575414125533330717070129570214408609899446880363795199801 : Rat) / 85153758442945045542892450869713219786437976194462826925529275978276681529)
def q11EdgeS000G037082P02LogP4 : Rat := ((11291315417958905086035362275778589275454627174607354914244252690951351685229508203386401 : Rat) / 374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161)
def q11EdgeS000G037082P02LogP5 : Rat := ((116394021661813741250496121253850396395517452646078460342419665186866625222317387948002545746689426187343133001 : Rat) / 1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049)
def q11EdgeS000G037082P02LogP6 : Rat := ((1199821967338125866259074542076344807279563015587668297541582043271449652942120365666573167279602607236582288590319089158249510439601 : Rat) / 7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841)
theorem q11EdgeS000G037082P02LogH6_exact : hsum (q11EdgeS000G037082P02LogY ^ 2) 6 0 = q11EdgeS000G037082P02LogH6 := by
  have hBridge1 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt2 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge6 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge8 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082P02LogH5_exact : hsum (q11EdgeS000G037082P02LogY ^ 2) 5 1 = q11EdgeS000G037082P02LogH5 := by
  have hBridge1 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt2 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge6 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge8 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10308278296493989506601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4399479250404758988205609 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH6)) = q11EdgeS000G037082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 5 0 q11EdgeS000G037082P02LogH6 q11EdgeS000G037082P02LogH5 q11EdgeS000G037082P02LogH6_exact hBridge32
theorem q11EdgeS000G037082P02LogH4_exact : hsum (q11EdgeS000G037082P02LogY ^ 2) 4 2 = q11EdgeS000G037082P02LogH4 := by
  have hBridge1 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt2 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge6 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge8 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P02LogH4 = N3.frac (48487046259120794775821108) (435548445790071139832355291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48394271754452348870261699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10308278296493989506601 : Int) * (1 : Int) * (48394271754452348870261699 : Int) = (10308278296493989506601 : Int) * 4399479250404758988205609 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH5) = N3.frac (10308278296493989506601) (48394271754452348870261699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48394271754452348870261699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435548445790071139832355291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48394271754452348870261699 + (10308278296493989506601 : Int) * 9) * (435548445790071139832355291 : Int) = (48487046259120794775821108 : Int) * 9 * 48394271754452348870261699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH5)) = N3.frac (48487046259120794775821108) (435548445790071139832355291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435548445790071139832355291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435548445790071139832355291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48487046259120794775821108 : Int) * 435548445790071139832355291 = (48487046259120794775821108 : Int) * 435548445790071139832355291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH5)) = q11EdgeS000G037082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 4 1 q11EdgeS000G037082P02LogH5 q11EdgeS000G037082P02LogH4 q11EdgeS000G037082P02LogH5_exact hBridge32
theorem q11EdgeS000G037082P02LogH3_exact : hsum (q11EdgeS000G037082P02LogY ^ 2) 3 3 = q11EdgeS000G037082P02LogH3 := by
  have hBridge1 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt2 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge6 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge8 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P02LogH3 = N3.frac (1919685075565757948759025965780890175940215174964575) (13413304448596219887641672217454491729619773729190533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P02LogH4 = N3.frac (48487046259120794775821108) (435548445790071139832355291) := rfl
  have hInt19 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435548445790071139832355291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1916186349799459983948810316779213104231396247027219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10308278296493989506601 : Int) * (48487046259120794775821108 : Int) * (1916186349799459983948810316779213104231396247027219 : Int) = (499817966613994972887949857382438815545561133908 : Int) * 4399479250404758988205609 * 435548445790071139832355291 := rfl
  have hBridge23 : ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH4) = N3.frac (499817966613994972887949857382438815545561133908) (1916186349799459983948810316779213104231396247027219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1916186349799459983948810316779213104231396247027219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13413304448596219887641672217454491729619773729190533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1916186349799459983948810316779213104231396247027219 + (499817966613994972887949857382438815545561133908 : Int) * 7) * (13413304448596219887641672217454491729619773729190533 : Int) = (1919685075565757948759025965780890175940215174964575 : Int) * 7 * 1916186349799459983948810316779213104231396247027219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH4)) = N3.frac (1919685075565757948759025965780890175940215174964575) (13413304448596219887641672217454491729619773729190533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13413304448596219887641672217454491729619773729190533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13413304448596219887641672217454491729619773729190533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1919685075565757948759025965780890175940215174964575 : Int) * 13413304448596219887641672217454491729619773729190533 = (1919685075565757948759025965780890175940215174964575 : Int) * 13413304448596219887641672217454491729619773729190533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH4)) = q11EdgeS000G037082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 3 2 q11EdgeS000G037082P02LogH4 q11EdgeS000G037082P02LogH3 q11EdgeS000G037082P02LogH4_exact hBridge32
theorem q11EdgeS000G037082P02LogH2_exact : hsum (q11EdgeS000G037082P02LogY ^ 2) 2 4 = q11EdgeS000G037082P02LogH2 := by
  have hBridge1 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt2 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge6 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge8 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P02LogH2 = N3.frac (59110497840963706195560919351047249581847945457409461289476381869405258597472) (295057773004804582806122342263556306560007587513813695296958941264728701497985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P02LogH3 = N3.frac (1919685075565757948759025965780890175940215174964575) (13413304448596219887641672217454491729619773729190533) := rfl
  have hInt19 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13413304448596219887641672217454491729619773729190533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59011554600960916561224468452711261312001517502762739059391788252945740299597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10308278296493989506601 : Int) * (1919685075565757948759025965780890175940215174964575 : Int) * (59011554600960916561224468452711261312001517502762739059391788252945740299597 : Int) = (19788648000557926867290179667197653969285590929344446016918723291903659575 : Int) * 4399479250404758988205609 * 13413304448596219887641672217454491729619773729190533 := rfl
  have hBridge23 : ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH3) = N3.frac (19788648000557926867290179667197653969285590929344446016918723291903659575) (59011554600960916561224468452711261312001517502762739059391788252945740299597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59011554600960916561224468452711261312001517502762739059391788252945740299597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295057773004804582806122342263556306560007587513813695296958941264728701497985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59011554600960916561224468452711261312001517502762739059391788252945740299597 + (19788648000557926867290179667197653969285590929344446016918723291903659575 : Int) * 5) * (295057773004804582806122342263556306560007587513813695296958941264728701497985 : Int) = (59110497840963706195560919351047249581847945457409461289476381869405258597472 : Int) * 5 * 59011554600960916561224468452711261312001517502762739059391788252945740299597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH3)) = N3.frac (59110497840963706195560919351047249581847945457409461289476381869405258597472) (295057773004804582806122342263556306560007587513813695296958941264728701497985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295057773004804582806122342263556306560007587513813695296958941264728701497985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295057773004804582806122342263556306560007587513813695296958941264728701497985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59110497840963706195560919351047249581847945457409461289476381869405258597472 : Int) * 295057773004804582806122342263556306560007587513813695296958941264728701497985 = (59110497840963706195560919351047249581847945457409461289476381869405258597472 : Int) * 295057773004804582806122342263556306560007587513813695296958941264728701497985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH3)) = q11EdgeS000G037082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 2 3 q11EdgeS000G037082P02LogH3 q11EdgeS000G037082P02LogH2 q11EdgeS000G037082P02LogH3_exact hBridge32
theorem q11EdgeS000G037082P02LogH1_exact : hsum (q11EdgeS000G037082P02LogY ^ 2) 1 5 = q11EdgeS000G037082P02LogH1 := by
  have hBridge1 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt2 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge6 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge8 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P02LogH1 = N3.frac (433309510797080693672651809651491149180556036603763188197238578681540302360743359709988957415038978627) (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P02LogH2 = N3.frac (59110497840963706195560919351047249581847945457409461289476381869405258597472) (295057773004804582806122342263556306560007587513813695296958941264728701497985) := rfl
  have hInt19 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (295057773004804582806122342263556306560007587513813695296958941264728701497985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10308278296493989506601 : Int) * (59110497840963706195560919351047249581847945457409461289476381869405258597472 : Int) * (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 : Int) = (609327461988960997962818493482100233101720035664380912337672819471015780741898183779592006545912672 : Int) * 4399479250404758988205609 * 295057773004804582806122342263556306560007587513813695296958941264728701497985 := rfl
  have hBridge23 : ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH2) = N3.frac (609327461988960997962818493482100233101720035664380912337672819471015780741898183779592006545912672) (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 + (609327461988960997962818493482100233101720035664380912337672819471015780741898183779592006545912672 : Int) * 3) * (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 : Int) = (433309510797080693672651809651491149180556036603763188197238578681540302360743359709988957415038978627 : Int) * 3 * 1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH2)) = N3.frac (433309510797080693672651809651491149180556036603763188197238578681540302360743359709988957415038978627) (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (433309510797080693672651809651491149180556036603763188197238578681540302360743359709988957415038978627 : Int) * 1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 = (433309510797080693672651809651491149180556036603763188197238578681540302360743359709988957415038978627 : Int) * 1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH2)) = q11EdgeS000G037082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 1 4 q11EdgeS000G037082P02LogH2 q11EdgeS000G037082P02LogH1 q11EdgeS000G037082P02LogH2_exact hBridge32
theorem q11EdgeS000G037082P02LogH0_exact : hsum (q11EdgeS000G037082P02LogY ^ 2) 0 6 = q11EdgeS000G037082P02LogH0 := by
  have hBridge1 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt2 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge6 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge8 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P02LogH0 = N3.frac (5715433109713027464381993981961332548114970310642191189471930526507647013912054656937281512453785767554029850914734847728241612) (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P02LogH1 = N3.frac (433309510797080693672651809651491149180556036603763188197238578681540302360743359709988957415038978627) (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865) := rfl
  have hInt19 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10308278296493989506601 : Int) * (433309510797080693672651809651491149180556036603763188197238578681540302360743359709988957415038978627 : Int) * (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 : Int) = (4466675025813974926190591752294125627191033859881974986802082880834210786828104948394479991895839074899325485021134714416827 : Int) * 4399479250404758988205609 * 1298100550005275198024066973474027146842362949704296421854702717586207859740004384578628096225479197865 := rfl
  have hBridge23 : ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH1) = N3.frac (4466675025813974926190591752294125627191033859881974986802082880834210786828104948394479991895839074899325485021134714416827) (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 + (4466675025813974926190591752294125627191033859881974986802082880834210786828104948394479991895839074899325485021134714416827 : Int) * 1) * (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 : Int) = (5715433109713027464381993981961332548114970310642191189471930526507647013912054656937281512453785767554029850914734847728241612 : Int) * 1 * 5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH1)) = N3.frac (5715433109713027464381993981961332548114970310642191189471930526507647013912054656937281512453785767554029850914734847728241612) (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5715433109713027464381993981961332548114970310642191189471930526507647013912054656937281512453785767554029850914734847728241612 : Int) * 5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 = (5715433109713027464381993981961332548114970310642191189471930526507647013912054656937281512453785767554029850914734847728241612 : Int) * 5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P02LogY ^ 2) * q11EdgeS000G037082P02LogH1)) = q11EdgeS000G037082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 0 5 q11EdgeS000G037082P02LogH1 q11EdgeS000G037082P02LogH0 q11EdgeS000G037082P02LogH1_exact hBridge32
theorem q11EdgeS000G037082P02LogP0_exact : (q11EdgeS000G037082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P02LogP0 := by
  have hBridge1 : q11EdgeS000G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082P02LogP1_exact : (q11EdgeS000G037082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P02LogP1 := by
  have hBridge1 : q11EdgeS000G037082P02LogP1 = N3.frac (10308278296493989506601) (4399479250404758988205609) := rfl
  have hBridge2 : q11EdgeS000G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt4 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge8 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge10 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10308278296493989506601 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 1 * 4399479250404758988205609 := rfl
  have hBridge15 : (q11EdgeS000G037082P02LogP0 * (q11EdgeS000G037082P02LogY ^ 2)) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10308278296493989506601 : Int) * 4399479250404758988205609 = (10308278296493989506601 : Int) * 4399479250404758988205609 := rfl
  have hBridge19 : (q11EdgeS000G037082P02LogP0 * (q11EdgeS000G037082P02LogY ^ 2)) = q11EdgeS000G037082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 0 q11EdgeS000G037082P02LogP0 q11EdgeS000G037082P02LogP1 q11EdgeS000G037082P02LogP0_exact hBridge19
theorem q11EdgeS000G037082P02LogP2_exact : (q11EdgeS000G037082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P02LogP2 := by
  have hBridge1 : q11EdgeS000G037082P02LogP2 = N3.frac (106260601437969026234937699696423899422573201) (19355417674742020039886972896759728325569659060881) := rfl
  have hBridge2 : q11EdgeS000G037082P02LogP1 = N3.frac (10308278296493989506601) (4399479250404758988205609) := rfl
  have hBridge3 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt4 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge8 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge10 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge9.trans hBridge8
  have hInt11 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19355417674742020039886972896759728325569659060881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10308278296493989506601 : Int) * (10308278296493989506601 : Int) * (19355417674742020039886972896759728325569659060881 : Int) = (106260601437969026234937699696423899422573201 : Int) * 4399479250404758988205609 * 4399479250404758988205609 := rfl
  have hBridge15 : (q11EdgeS000G037082P02LogP1 * (q11EdgeS000G037082P02LogY ^ 2)) = N3.frac (106260601437969026234937699696423899422573201) (19355417674742020039886972896759728325569659060881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19355417674742020039886972896759728325569659060881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19355417674742020039886972896759728325569659060881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106260601437969026234937699696423899422573201 : Int) * 19355417674742020039886972896759728325569659060881 = (106260601437969026234937699696423899422573201 : Int) * 19355417674742020039886972896759728325569659060881 := rfl
  have hBridge19 : (q11EdgeS000G037082P02LogP1 * (q11EdgeS000G037082P02LogY ^ 2)) = q11EdgeS000G037082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 1 q11EdgeS000G037082P02LogP1 q11EdgeS000G037082P02LogP2 q11EdgeS000G037082P02LogP1_exact hBridge19
theorem q11EdgeS000G037082P02LogP3_exact : (q11EdgeS000G037082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P02LogP3 := by
  have hBridge1 : q11EdgeS000G037082P02LogP3 = N3.frac (1095363851575414125533330717070129570214408609899446880363795199801) (85153758442945045542892450869713219786437976194462826925529275978276681529) := rfl
  have hBridge2 : q11EdgeS000G037082P02LogP2 = N3.frac (106260601437969026234937699696423899422573201) (19355417674742020039886972896759728325569659060881) := rfl
  have hBridge3 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt4 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge8 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge10 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge9.trans hBridge8
  have hInt11 : (19355417674742020039886972896759728325569659060881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85153758442945045542892450869713219786437976194462826925529275978276681529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106260601437969026234937699696423899422573201 : Int) * (10308278296493989506601 : Int) * (85153758442945045542892450869713219786437976194462826925529275978276681529 : Int) = (1095363851575414125533330717070129570214408609899446880363795199801 : Int) * 19355417674742020039886972896759728325569659060881 * 4399479250404758988205609 := rfl
  have hBridge15 : (q11EdgeS000G037082P02LogP2 * (q11EdgeS000G037082P02LogY ^ 2)) = N3.frac (1095363851575414125533330717070129570214408609899446880363795199801) (85153758442945045542892450869713219786437976194462826925529275978276681529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85153758442945045542892450869713219786437976194462826925529275978276681529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85153758442945045542892450869713219786437976194462826925529275978276681529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1095363851575414125533330717070129570214408609899446880363795199801 : Int) * 85153758442945045542892450869713219786437976194462826925529275978276681529 = (1095363851575414125533330717070129570214408609899446880363795199801 : Int) * 85153758442945045542892450869713219786437976194462826925529275978276681529 := rfl
  have hBridge19 : (q11EdgeS000G037082P02LogP2 * (q11EdgeS000G037082P02LogY ^ 2)) = q11EdgeS000G037082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 2 q11EdgeS000G037082P02LogP2 q11EdgeS000G037082P02LogP3 q11EdgeS000G037082P02LogP2_exact hBridge19
theorem q11EdgeS000G037082P02LogP4_exact : (q11EdgeS000G037082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P02LogP4 := by
  have hBridge1 : q11EdgeS000G037082P02LogP4 = N3.frac (11291315417958905086035362275778589275454627174607354914244252690951351685229508203386401) (374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161) := rfl
  have hBridge2 : q11EdgeS000G037082P02LogP3 = N3.frac (1095363851575414125533330717070129570214408609899446880363795199801) (85153758442945045542892450869713219786437976194462826925529275978276681529) := rfl
  have hBridge3 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt4 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge8 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge10 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge9.trans hBridge8
  have hInt11 : (85153758442945045542892450869713219786437976194462826925529275978276681529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1095363851575414125533330717070129570214408609899446880363795199801 : Int) * (10308278296493989506601 : Int) * (374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161 : Int) = (11291315417958905086035362275778589275454627174607354914244252690951351685229508203386401 : Int) * 85153758442945045542892450869713219786437976194462826925529275978276681529 * 4399479250404758988205609 := rfl
  have hBridge15 : (q11EdgeS000G037082P02LogP3 * (q11EdgeS000G037082P02LogY ^ 2)) = N3.frac (11291315417958905086035362275778589275454627174607354914244252690951351685229508203386401) (374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11291315417958905086035362275778589275454627174607354914244252690951351685229508203386401 : Int) * 374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161 = (11291315417958905086035362275778589275454627174607354914244252690951351685229508203386401 : Int) * 374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161 := rfl
  have hBridge19 : (q11EdgeS000G037082P02LogP3 * (q11EdgeS000G037082P02LogY ^ 2)) = q11EdgeS000G037082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 3 q11EdgeS000G037082P02LogP3 q11EdgeS000G037082P02LogP4 q11EdgeS000G037082P02LogP3_exact hBridge19
theorem q11EdgeS000G037082P02LogP5_exact : (q11EdgeS000G037082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P02LogP5 := by
  have hBridge1 : q11EdgeS000G037082P02LogP5 = N3.frac (116394021661813741250496121253850396395517452646078460342419665186866625222317387948002545746689426187343133001) (1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049) := rfl
  have hBridge2 : q11EdgeS000G037082P02LogP4 = N3.frac (11291315417958905086035362275778589275454627174607354914244252690951351685229508203386401) (374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161) := rfl
  have hBridge3 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt4 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge8 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge10 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge9.trans hBridge8
  have hInt11 : (374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11291315417958905086035362275778589275454627174607354914244252690951351685229508203386401 : Int) * (10308278296493989506601 : Int) * (1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049 : Int) = (116394021661813741250496121253850396395517452646078460342419665186866625222317387948002545746689426187343133001 : Int) * 374632193363715785865531594076198310777016724301384248731515935811315399636364901754293822864496161 * 4399479250404758988205609 := rfl
  have hBridge15 : (q11EdgeS000G037082P02LogP4 * (q11EdgeS000G037082P02LogY ^ 2)) = N3.frac (116394021661813741250496121253850396395517452646078460342419665186866625222317387948002545746689426187343133001) (1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116394021661813741250496121253850396395517452646078460342419665186866625222317387948002545746689426187343133001 : Int) * 1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049 = (116394021661813741250496121253850396395517452646078460342419665186866625222317387948002545746689426187343133001 : Int) * 1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049 := rfl
  have hBridge19 : (q11EdgeS000G037082P02LogP4 * (q11EdgeS000G037082P02LogY ^ 2)) = q11EdgeS000G037082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 4 q11EdgeS000G037082P02LogP4 q11EdgeS000G037082P02LogP5 q11EdgeS000G037082P02LogP4_exact hBridge19
theorem q11EdgeS000G037082P02LogP6_exact : (q11EdgeS000G037082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P02LogP6 := by
  have hBridge1 : q11EdgeS000G037082P02LogP6 = N3.frac (1199821967338125866259074542076344807279563015587668297541582043271449652942120365666573167279602607236582288590319089158249510439601) (7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841) := rfl
  have hBridge2 : q11EdgeS000G037082P02LogP5 = N3.frac (116394021661813741250496121253850396395517452646078460342419665186866625222317387948002545746689426187343133001) (1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049) := rfl
  have hBridge3 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hInt4 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge8 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge10 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge9.trans hBridge8
  have hInt11 : (1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116394021661813741250496121253850396395517452646078460342419665186866625222317387948002545746689426187343133001 : Int) * (10308278296493989506601 : Int) * (7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841 : Int) = (1199821967338125866259074542076344807279563015587668297541582043271449652942120365666573167279602607236582288590319089158249510439601 : Int) * 1648186561237291050347995206409534898264871364150738590038998107828806003787944170848163645732147165506242575881591259167049 * 4399479250404758988205609 := rfl
  have hBridge15 : (q11EdgeS000G037082P02LogP5 * (q11EdgeS000G037082P02LogY ^ 2)) = N3.frac (1199821967338125866259074542076344807279563015587668297541582043271449652942120365666573167279602607236582288590319089158249510439601) (7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1199821967338125866259074542076344807279563015587668297541582043271449652942120365666573167279602607236582288590319089158249510439601 : Int) * 7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841 = (1199821967338125866259074542076344807279563015587668297541582043271449652942120365666573167279602607236582288590319089158249510439601 : Int) * 7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841 := rfl
  have hBridge19 : (q11EdgeS000G037082P02LogP5 * (q11EdgeS000G037082P02LogY ^ 2)) = q11EdgeS000G037082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02LogY ^ 2) 5 q11EdgeS000G037082P02LogP5 q11EdgeS000G037082P02LogP6 q11EdgeS000G037082P02LogP5_exact hBridge19
def q11EdgeS000G037082P02LogPositive : QI := ⟨((1417719255735 : Rat) / 1099511627776), ((1417719255737 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P02LogPositive_exact : logPos q11EdgeS000G037082P02LogArgument q11EdgeS000G037082P02LogK = q11EdgeS000G037082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082P02LogArgument q11EdgeS000G037082P02LogK q11EdgeS000G037082P02LogDown q11EdgeS000G037082P02LogUp q11EdgeS000G037082P02LogY q11EdgeS000G037082P02LogH0 q11EdgeS000G037082P02LogP6 q11EdgeS000G037082P02LogPositive
    q11EdgeS000G037082P02LogDown_exact q11EdgeS000G037082P02LogUp_exact q11EdgeS000G037082P02LogY_exact q11EdgeS000G037082P02LogH0_exact q11EdgeS000G037082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P02LogDown = N3.frac (997981936077) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082P02LogUp = N3.frac (498990968039) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G037082P02LogY = N3.frac (-101529691699) (2097493563853) := rfl
  have hBridge7 : q11EdgeS000G037082P02LogH0 = N3.frac (5715433109713027464381993981961332548114970310642191189471930526507647013912054656937281512453785767554029850914734847728241612) (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785) := rfl
  have hBridge8 : q11EdgeS000G037082P02LogP6 = N3.frac (1199821967338125866259074542076344807279563015587668297541582043271449652942120365666573167279602607236582288590319089158249510439601) (7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997981936077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997981936076 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097493563853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097493563852 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101529691699 : Int) * 1 < (0 : Int) * 2097493563853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101529691698 rfl
  have hBridge16 : q11EdgeS000G037082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082P02LogY) = N3.frac (101529691699) (2097493563853) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101529691699) (2097493563853))
  have hInt18 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101529691699 : Int) * (5715433109713027464381993981961332548114970310642191189471930526507647013912054656937281512453785767554029850914734847728241612 : Int) * (11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 : Int) = (-580286161555420520822623552555407460949327019246039930168899200970668148488408873218479403538605297965154728088415962226180081401742778788 : Int) * 2097493563853 * 5710966434687213489455803390209038422487779276782309214485128443626812803125226551988887032461889928479130525429713713013824785 := rfl
  have hBridge22 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0) = N3.frac (-580286161555420520822623552555407460949327019246039930168899200970668148488408873218479403538605297965154728088415962226180081401742778788) (11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-580286161555420520822623552555407460949327019246039930168899200970668148488408873218479403538605297965154728088415962226180081401742778788 : Int) * (11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 : Int) = (-1160572323110841041645247105110814921898654038492079860337798401941336296976817746436958807077210595930309456176831924452360162803485557576 : Int) * 1 * 11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) = N3.frac (-1160572323110841041645247105110814921898654038492079860337798401941336296976817746436958807077210595930309456176831924452360162803485557576) (11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15209266835624147920644026069104890685282304295457295301775862595249058127088617380068880440753546979592552736499814606682945823665250675352044034668591317981373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101529691699 : Int) * (1199821967338125866259074542076344807279563015587668297541582043271449652942120365666573167279602607236582288590319089158249510439601 : Int) * (15209266835624147920644026069104890685282304295457295301775862595249058127088617380068880440753546979592552736499814606682945823665250675352044034668591317981373 : Int) = (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099 : Int) * 2097493563853 * 7251162576959434627117198133767965550213337975867398649252003233650495531358512537099056282828769744519884442870327500935723474907788573392489777841 := rfl
  have hBridge32 : ((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) = N3.frac (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099) (15209266835624147920644026069104890685282304295457295301775862595249058127088617380068880440753546979592552736499814606682945823665250675352044034668591317981373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097493563853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101529691699 : Int) * (-101529691699 : Int) * (4399479250404758988205609 : Int) = (10308278296493989506601 : Int) * 2097493563853 * 2097493563853 := rfl
  have hBridge37 : (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) = N3.frac (10308278296493989506601) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082P02LogY ^ 2) = (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogY) := pow_two q11EdgeS000G037082P02LogY
  have hBridge39 : (q11EdgeS000G037082P02LogY ^ 2) = N3.frac (10308278296493989506601) (4399479250404758988205609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4399479250404758988205609 - (10308278296493989506601 : Int) * 1) * (4399479250404758988205609 : Int) = (4389170972108264998699008 : Int) * 1 * 4399479250404758988205609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2)) = N3.frac (4389170972108264998699008) (4399479250404758988205609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15209266835624147920644026069104890685282304295457295301775862595249058127088617380068880440753546979592552736499814606682945823665250675352044034668591317981373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4399479250404758988205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15173630491797131100102597048542478304442638431620133696272545356045031551570771493801474287751821828814408704024528958448298045202578167055538894180232384741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4389170972108264998699008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099 : Int) * 4399479250404758988205609 * (15173630491797131100102597048542478304442638431620133696272545356045031551570771493801474287751821828814408704024528958448298045202578167055538894180232384741376 : Int) = (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099 : Int) * 15209266835624147920644026069104890685282304295457295301775862595249058127088617380068880440753546979592552736499814606682945823665250675352044034668591317981373 * (4389170972108264998699008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))) = N3.frac (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099) (15173630491797131100102597048542478304442638431620133696272545356045031551570771493801474287751821828814408704024528958448298045202578167055538894180232384741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15173630491797131100102597048542478304442638431620133696272545356045031551570771493801474287751821828814408704024528958448298045202578167055538894180232384741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7586815245898565550051298524271239152221319215810066848136272678022515775785385746900737143875910914407204352012264479224149022601289083527769447090116192370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099 : Int) * (7586815245898565550051298524271239152221319215810066848136272678022515775785385746900737143875910914407204352012264479224149022601289083527769447090116192370688 : Int) = (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099 : Int) * 1 * 15173630491797131100102597048542478304442638431620133696272545356045031551570771493801474287751821828814408704024528958448298045202578167055538894180232384741376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2)))) = N3.frac (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099) (7586815245898565550051298524271239152221319215810066848136272678022515775785385746900737143875910914407204352012264479224149022601289083527769447090116192370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G037082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G037082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G037082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498990968039 : Int) * 1099511627776 - (997981936077 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G037082P02LogUp - q11EdgeS000G037082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997981936077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997981936077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997981936077 : Int) = (1 : Int) * 1099511627776 * (997981936077 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082P02LogUp - q11EdgeS000G037082P02LogDown) / q11EdgeS000G037082P02LogDown) = N3.frac (1) (997981936077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7586815245898565550051298524271239152221319215810066848136272678022515775785385746900737143875910914407204352012264479224149022601289083527769447090116192370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1160572323110841041645247105110814921898654038492079860337798401941336296976817746436958807077210595930309456176831924452360162803485557576 : Int) * 7586815245898565550051298524271239152221319215810066848136272678022515775785385746900737143875910914407204352012264479224149022601289083527769447090116192370688 - (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099 : Int) * 11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605) * (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 : Int) = (-121284532181675201041497949170727705089305747228531305776864881726410282017149172706620937749566554123207708039695894477891513067570235736299099565904947312922159 : Int) * 11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 * 7586815245898565550051298524271239152221319215810066848136272678022515775785385746900737143875910914407204352012264479224149022601289083527769447090116192370688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))))) = N3.frac (-121284532181675201041497949170727705089305747228531305776864881726410282017149172706620937749566554123207708039695894477891513067570235736299099565904947312922159) (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-121284532181675201041497949170727705089305747228531305776864881726410282017149172706620937749566554123207708039695894477891513067570235736299099565904947312922159 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520) * (119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 : Int) = (153933785902898638897540502246187591213764841516466311747286106219787227487768496737387179790841369578211407955913392093787858488654935681357286436767027504674898981874259918593 : Int) * 1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))))) + ((q11EdgeS000G037082P02LogK : Rat) * L2.lo)) = N3.frac (153933785902898638897540502246187591213764841516466311747286106219787227487768496737387179790841369578211407955913392093787858488654935681357286436767027504674898981874259918593) (119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7586815245898565550051298524271239152221319215810066848136272678022515775785385746900737143875910914407204352012264479224149022601289083527769447090116192370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1160572323110841041645247105110814921898654038492079860337798401941336296976817746436958807077210595930309456176831924452360162803485557576 : Int) * 7586815245898565550051298524271239152221319215810066848136272678022515775785385746900737143875910914407204352012264479224149022601289083527769447090116192370688 + (121817554437527566889741144718070891603913603876058693555673024486064760632014029017476318303724007243966786115018942438271566217450371490572099 : Int) * 11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605) * (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 : Int) = (-121284532181675160841704984786630631474727990265137076485375602627041408645051092305249929184936978356022667810773503968852095111319231106682247807282355424129489 : Int) * 11978715340136944581328509090462835607436101253597764652753453029691262791174820296779193646969506806489498765918330660170872613748151496605 * 7586815245898565550051298524271239152221319215810066848136272678022515775785385746900737143875910914407204352012264479224149022601289083527769447090116192370688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))))) = N3.frac (-121284532181675160841704984786630631474727990265137076485375602627041408645051092305249929184936978356022667810773503968852095111319231106682247807282355424129489) (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997981936077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-121284532181675160841704984786630631474727990265137076485375602627041408645051092305249929184936978356022667810773503968852095111319231106682247807282355424129489 : Int) * 997981936077 + (1 : Int) * 1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520) * (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 : Int) = (-121284532180420804955771716839642858917904180206473765874018418589926751069710082856654728439042123630610462066179296328055408736496270645935145924563954082443729 : Int) * 1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 * 997981936077 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))))) + ((q11EdgeS000G037082P02LogUp - q11EdgeS000G037082P02LogDown) / q11EdgeS000G037082P02LogDown)) = N3.frac (-121284532180420804955771716839642858917904180206473765874018418589926751069710082856654728439042123630610462066179296328055408736496270645935145924563954082443729) (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-121284532180420804955771716839642858917904180206473765874018418589926751069710082856654728439042123630610462066179296328055408736496270645935145924563954082443729 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520) * (119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 : Int) = (153933785903018267430735032863160645413261920939900287808447099650659272337862725466035712612166062093496374351386457351011987380336417268624964012717594619318243280956037333247 : Int) * 1251824515573263315758464256504754460116517670608661029942484991873715103004588648238621628739525300877188718082023639071984588729212698782081958769869171741163520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))))) + ((q11EdgeS000G037082P02LogUp - q11EdgeS000G037082P02LogDown) / q11EdgeS000G037082P02LogDown)) + ((q11EdgeS000G037082P02LogK : Rat) * L2.hi)) = N3.frac (153933785903018267430735032863160645413261920939900287808447099650659272337862725466035712612166062093496374351386457351011987380336417268624964012717594619318243280956037333247) (119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417719255735 : Int) * 119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 ≤ (153933785902898638897540502246187591213764841516466311747286106219787227487768496737387179790841369578211407955913392093787858488654935681357286436767027504674898981874259918593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59862812503759502626744256401039604906715939431155907987217662211836967082092447316345084276911269079869352797474339904533400674331580775664584728921374528932642447502677639168 rfl
  have hInt115 : (153933785902898638897540502246187591213764841516466311747286106219787227487768496737387179790841369578211407955913392093787858488654935681357286436767027504674898981874259918593 : Int) * 1099511627776 < ((1417719255735 : Int)+1) * 119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59520476411232192372804107904910031563746637493040433521884681526119566636454291140249538214880007935548577622640524356329387404855116114411285667680223423067357552497322360831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))))) + ((q11EdgeS000G037082P02LogK : Rat) * L2.lo))) = N3.frac (1417719255735) 1099511627776 := root129_rdn_cert (1417719255735 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417719255737 : Int)-1) * 119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 < (153933785903018267430735032863160645413261920939900287808447099650659272337862725466035712612166062093496374351386457351011987380336417268624964012717594619318243280956037333247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72012486849941415555508288914396405854099941177900386053480282774663769783157035828624893888777154052500760912133576600007218327201251650130633064158872544747509773035133468671 rfl
  have hInt119 : (153933785903018267430735032863160645413261920939900287808447099650659272337862725466035712612166062093496374351386457351011987380336417268624964012717594619318243280956037333247 : Int) * 1099511627776 ≤ (1417719255737 : Int) * 119383288914991694999548364305949636470462576924196341509102343737956533718546738456594622491791277015417930420114864260862788079186696890075870396601597952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47370802065050279444040075391553230616362635746295955455622060963292763935389702627969728603014122962917169507981287660855569751985445239945237332442725407252490226964866531328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))))) + ((q11EdgeS000G037082P02LogUp - q11EdgeS000G037082P02LogDown) / q11EdgeS000G037082P02LogDown)) + ((q11EdgeS000G037082P02LogK : Rat) * L2.hi))) = N3.frac (1417719255737) 1099511627776 := root129_rup_cert (1417719255737 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082P02LogPositive.lo = N3.frac (1417719255735) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G037082P02LogPositive.hi = N3.frac (1417719255737) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417719255735 : Int) * 1099511627776 = (1417719255735 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))))) + ((q11EdgeS000G037082P02LogK : Rat) * L2.lo))) = q11EdgeS000G037082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417719255737 : Int) * 1099511627776 = (1417719255737 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082P02LogY * q11EdgeS000G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P02LogY) * q11EdgeS000G037082P02LogP6) / ((1 : Rat) - (q11EdgeS000G037082P02LogY ^ 2))))) + ((q11EdgeS000G037082P02LogUp - q11EdgeS000G037082P02LogDown) / q11EdgeS000G037082P02LogDown)) + ((q11EdgeS000G037082P02LogK : Rat) * L2.hi))) = q11EdgeS000G037082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082P02LogValue : QI := ⟨((1417719255735 : Rat) / 1099511627776), ((1417719255737 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P02LogValue_exact : logI q11EdgeS000G037082P02LogArgument = q11EdgeS000G037082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082P02LogArgument q11EdgeS000G037082P02LogK q11EdgeS000G037082P02LogPositive q11EdgeS000G037082P02LogValue q11EdgeS000G037082P02LogK_exact q11EdgeS000G037082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P02LogArgument = N3.frac (5682265471901093442159480360390602513103161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (5682265471901093442159480360390602513103161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5682265471901093442159480360390602513103160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P02LogPositive.lo = N3.frac (1417719255735) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082P02LogPositive.hi = N3.frac (1417719255737) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082P02LogValue.lo = N3.frac (1417719255735) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082P02LogValue.hi = N3.frac (1417719255737) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1417719255735 : Int) * 1099511627776 = (1417719255735 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082P02LogPositive.lo = q11EdgeS000G037082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1417719255737 : Int) * 1099511627776 = (1417719255737 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082P02LogPositive.hi = q11EdgeS000G037082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082P02AtanMagnitude : Rat := ((2382327272879863559381 : Rat) / 82354336825000000000)
def q11EdgeS000G037082P02AtanReduced : Rat := ((82354336825000000000 : Rat) / 2382327272879863559381)
def q11EdgeS000G037082P02AtanRatio : Rat := ((82354336825000000000 : Rat) / 2382327272879863559381)
def q11EdgeS000G037082P02AtanDown : Rat := ((4751107875 : Rat) / 137438953472)
def q11EdgeS000G037082P02AtanUp : Rat := ((38008863001 : Rat) / 1099511627776)
def q11EdgeS000G037082P02AtanIndex : Nat := 0
theorem q11EdgeS000G037082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082P02AtanArgument = q11EdgeS000G037082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082P02AtanArgument = N3.frac (2382327272879863559381) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (2382327272879863559381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382327272879863559381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082P02AtanMagnitude = N3.frac (2382327272879863559381) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382327272879863559381 : Int) * 82354336825000000000 = (2382327272879863559381 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082P02AtanArgument = q11EdgeS000G037082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082P02AtanMagnitude = q11EdgeS000G037082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G037082P02AtanMagnitude = N3.frac (2382327272879863559381) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (2382327272879863559381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2299972936054863559380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (2382327272879863559381 : Int) = (82354336825000000000 : Int) * 1 * (2382327272879863559381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082P02AtanMagnitude) = N3.frac (82354336825000000000) (2382327272879863559381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082P02AtanReduced = N3.frac (82354336825000000000) (2382327272879863559381) := rfl
  have hInt14 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 2382327272879863559381 = (82354336825000000000 : Int) * 2382327272879863559381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082P02AtanMagnitude) = q11EdgeS000G037082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082P02AtanIndex_exact : atIdx q11EdgeS000G037082P02AtanReduced = q11EdgeS000G037082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G037082P02AtanReduced = N3.frac (82354336825000000000) (2382327272879863559381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382327272879863559381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382327272879863559380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 2382327272879863559381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1723492578279863559380 rfl
  have hBridge13 : q11EdgeS000G037082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082P02AtanIndex]
theorem q11EdgeS000G037082P02AtanRatio_exact : (q11EdgeS000G037082P02AtanReduced - (q11EdgeS000G037082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082P02AtanReduced * ((q11EdgeS000G037082P02AtanIndex : Rat) / 4)) = q11EdgeS000G037082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G037082P02AtanReduced = N3.frac (82354336825000000000) (2382327272879863559381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 2382327272879863559381) * (2382327272879863559381 : Int) = (82354336825000000000 : Int) * 2382327272879863559381 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082P02AtanReduced - ((q11EdgeS000G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (2382327272879863559381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382327272879863559381 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082P02AtanReduced * ((q11EdgeS000G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082P02AtanReduced * ((q11EdgeS000G037082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (2382327272879863559381 : Int) = (82354336825000000000 : Int) * 2382327272879863559381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P02AtanReduced - ((q11EdgeS000G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P02AtanReduced * ((q11EdgeS000G037082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (2382327272879863559381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082P02AtanRatio = N3.frac (82354336825000000000) (2382327272879863559381) := rfl
  have hInt35 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382327272879863559381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 2382327272879863559381 = (82354336825000000000 : Int) * 2382327272879863559381 := rfl
  have hBridge38 : ((q11EdgeS000G037082P02AtanReduced - ((q11EdgeS000G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P02AtanReduced * ((q11EdgeS000G037082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082P02AtanDown_exact : rdn q11EdgeS000G037082P02AtanRatio = q11EdgeS000G037082P02AtanDown := by
  have hBridge1 : q11EdgeS000G037082P02AtanRatio = N3.frac (82354336825000000000) (2382327272879863559381) := rfl
  have hInt2 : 0 < (2382327272879863559381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38008863000 : Int) * 2382327272879863559381 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 814380163995206197000 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((38008863000 : Int)+1) * 2382327272879863559381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1567947108884657362380 rfl
  have hBridge5 : (rdn q11EdgeS000G037082P02AtanRatio) = N3.frac (38008863000) 1099511627776 := root129_rdn_cert (38008863000 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38008863000 : Int) * 137438953472 = (4751107875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082P02AtanRatio) = q11EdgeS000G037082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082P02AtanUp_exact : rup q11EdgeS000G037082P02AtanRatio = q11EdgeS000G037082P02AtanUp := by
  have hBridge1 : q11EdgeS000G037082P02AtanRatio = N3.frac (82354336825000000000) (2382327272879863559381) := rfl
  have hInt2 : 0 < (2382327272879863559381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38008863001 : Int)-1) * 2382327272879863559381 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814380163995206196999 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (38008863001 : Int) * 2382327272879863559381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1567947108884657362381 rfl
  have hBridge5 : (rup q11EdgeS000G037082P02AtanRatio) = N3.frac (38008863001) 1099511627776 := root129_rup_cert (38008863001 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P02AtanUp = N3.frac (38008863001) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38008863001 : Int) * 1099511627776 = (38008863001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082P02AtanRatio) = q11EdgeS000G037082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082P02AtanH0 : Rat := ((185104175511951348419826375868125151994620333810639254534403320849365424996585176620307282713077689870783630378273 : Rat) / (77 * 2 ^ 370))
def q11EdgeS000G037082P02AtanH1 : Rat := ((9796212674757035693234649035833683388694192033700032391781646973009997532175175136390002997 : Rat) / (231 * 2 ^ 296))
def q11EdgeS000G037082P02AtanH2 : Rat := ((518536396808952073687116408660238495416662340525314993778382038000533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G037082P02AtanH3 : Rat := ((3921286697810920355075013845258114037419537591 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G037082P02AtanH4 : Rat := ((207580968011905406261999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G037082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P02AtanP1 : Rat := ((22573026039887015625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G037082P02AtanP2 : Rat := ((509541504597417283122036515468994140625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G037082P02AtanP3 : Rat := ((11501893651680709820226283943164726204508104740142822265625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G037082P02AtanP4 : Rat := ((259632544907399818272100013442896615573940811578028889924545347690582275390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G037082P02AtanP5 : Rat := ((5860692196996871065731359407588268556422098212869342655255919410720299011887051165103912353515625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G037082P02AtanP6 : Rat := ((132293557574573013720331459197771718162062501410357631872004952085765834232242074205031776815303601324558258056640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G037082P02AtanH6_exact : hsum (-q11EdgeS000G037082P02AtanDown ^ 2) 6 0 = q11EdgeS000G037082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge8 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (-22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082P02AtanH5_exact : hsum (-q11EdgeS000G037082P02AtanDown ^ 2) 5 1 = q11EdgeS000G037082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge8 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (-22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22573026039887015625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH6)) = q11EdgeS000G037082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P02AtanDown ^ 2) 5 0 q11EdgeS000G037082P02AtanH6 q11EdgeS000G037082P02AtanH5 q11EdgeS000G037082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad2e89ec11d9bbce : q11EdgeS000G037082P02AtanH4 = N3.frac (207580968011905406261999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanH4_exact : hsum (-q11EdgeS000G037082P02AtanDown ^ 2) 4 2 = q11EdgeS000G037082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge8 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (-22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P02AtanH4 = N3.frac (207580968011905406261999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ad2e89ec11d9bbce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22573026039887015625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-22573026039887015625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH5) = N3.frac (-22573026039887015625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-22573026039887015625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207580968011905406261999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH5)) = N3.frac (207580968011905406261999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207580968011905406261999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207580968011905406261999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH5)) = q11EdgeS000G037082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P02AtanDown ^ 2) 4 1 q11EdgeS000G037082P02AtanH5 q11EdgeS000G037082P02AtanH4 q11EdgeS000G037082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5fd1d3f70a7ba3e : q11EdgeS000G037082P02AtanH3 = N3.frac (3921286697810920355075013845258114037419537591) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanH3_exact : hsum (-q11EdgeS000G037082P02AtanDown ^ 2) 3 3 = q11EdgeS000G037082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge8 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (-22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P02AtanH3 = N3.frac (3921286697810920355075013845258114037419537591) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d5fd1d3f70a7ba3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P02AtanH4 = N3.frac (207580968011905406261999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ad2e89ec11d9bbce
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22573026039887015625 : Int) * (207580968011905406261999 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-520636732924188262181795818285369661859375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH4) = N3.frac (-520636732924188262181795818285369661859375) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-520636732924188262181795818285369661859375 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3921286697810920355075013845258114037419537591 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH4)) = N3.frac (3921286697810920355075013845258114037419537591) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3921286697810920355075013845258114037419537591 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3921286697810920355075013845258114037419537591 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH4)) = q11EdgeS000G037082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P02AtanDown ^ 2) 3 2 q11EdgeS000G037082P02AtanH4 q11EdgeS000G037082P02AtanH3 q11EdgeS000G037082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c013803db867c1cb : q11EdgeS000G037082P02AtanH2 = N3.frac (518536396808952073687116408660238495416662340525314993778382038000533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanH2_exact : hsum (-q11EdgeS000G037082P02AtanDown ^ 2) 2 4 = q11EdgeS000G037082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge8 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (-22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P02AtanH2 = N3.frac (518536396808952073687116408660238495416662340525314993778382038000533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c013803db867c1cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P02AtanH3 = N3.frac (3921286697810920355075013845258114037419537591) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d5fd1d3f70a7ba3e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-22573026039887015625 : Int) * (3921286697810920355075013845258114037419537591 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-88515306739548472044726352977879010170537921718205296572491859375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH3) = N3.frac (-88515306739548472044726352977879010170537921718205296572491859375) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-88515306739548472044726352977879010170537921718205296572491859375 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518536396808952073687116408660238495416662340525314993778382038000533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH3)) = N3.frac (518536396808952073687116408660238495416662340525314993778382038000533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518536396808952073687116408660238495416662340525314993778382038000533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518536396808952073687116408660238495416662340525314993778382038000533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH3)) = q11EdgeS000G037082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P02AtanDown ^ 2) 2 3 q11EdgeS000G037082P02AtanH3 q11EdgeS000G037082P02AtanH2 q11EdgeS000G037082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0d7021eb524cabca : q11EdgeS000G037082P02AtanH1 = N3.frac (9796212674757035693234649035833683388694192033700032391781646973009997532175175136390002997) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanH1_exact : hsum (-q11EdgeS000G037082P02AtanDown ^ 2) 1 5 = q11EdgeS000G037082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge8 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (-22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P02AtanH1 = N3.frac (9796212674757035693234649035833683388694192033700032391781646973009997532175175136390002997) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0d7021eb524cabca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P02AtanH2 = N3.frac (518536396808952073687116408660238495416662340525314993778382038000533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c013803db867c1cb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-22573026039887015625 : Int) * (518536396808952073687116408660238495416662340525314993778382038000533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-2340987117559532310748613212149670455333203605761938134926313169320824311960920705865625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH2) = N3.frac (-2340987117559532310748613212149670455333203605761938134926313169320824311960920705865625) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-2340987117559532310748613212149670455333203605761938134926313169320824311960920705865625 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9796212674757035693234649035833683388694192033700032391781646973009997532175175136390002997 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH2)) = N3.frac (9796212674757035693234649035833683388694192033700032391781646973009997532175175136390002997) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9796212674757035693234649035833683388694192033700032391781646973009997532175175136390002997 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9796212674757035693234649035833683388694192033700032391781646973009997532175175136390002997 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH2)) = q11EdgeS000G037082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P02AtanDown ^ 2) 1 4 q11EdgeS000G037082P02AtanH2 q11EdgeS000G037082P02AtanH1 q11EdgeS000G037082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_40303003a1d2c46e : q11EdgeS000G037082P02AtanH0 = N3.frac (185104175511951348419826375868125151994620333810639254534403320849365424996585176620307282713077689870783630378273) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanH0_exact : hsum (-q11EdgeS000G037082P02AtanDown ^ 2) 0 6 = q11EdgeS000G037082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge8 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (-22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P02AtanH0 = N3.frac (185104175511951348419826375868125151994620333810639254534403320849365424996585176620307282713077689870783630378273) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_40303003a1d2c46e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P02AtanH1 = N3.frac (9796212674757035693234649035833683388694192033700032391781646973009997532175175136390002997) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0d7021eb524cabca
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-22573026039887015625 : Int) * (9796212674757035693234649035833683388694192033700032391781646973009997532175175136390002997 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-73710054599853932803390227520493939897483805683950631125157674006192215651469929918455911564552825878378609375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH1) = N3.frac (-73710054599853932803390227520493939897483805683950631125157674006192215651469929918455911564552825878378609375) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-73710054599853932803390227520493939897483805683950631125157674006192215651469929918455911564552825878378609375 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (185104175511951348419826375868125151994620333810639254534403320849365424996585176620307282713077689870783630378273 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH1)) = N3.frac (185104175511951348419826375868125151994620333810639254534403320849365424996585176620307282713077689870783630378273) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (185104175511951348419826375868125151994620333810639254534403320849365424996585176620307282713077689870783630378273 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (185104175511951348419826375868125151994620333810639254534403320849365424996585176620307282713077689870783630378273 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P02AtanDown ^ 2)) * q11EdgeS000G037082P02AtanH1)) = q11EdgeS000G037082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P02AtanDown ^ 2) 0 5 q11EdgeS000G037082P02AtanH1 q11EdgeS000G037082P02AtanH0 q11EdgeS000G037082P02AtanH1_exact hBridge33
theorem q11EdgeS000G037082P02AtanP0_exact : (q11EdgeS000G037082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_46719c3c171c874a : q11EdgeS000G037082P02AtanP1 = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanP1_exact : (q11EdgeS000G037082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G037082P02AtanP1 = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_46719c3c171c874a
  have hBridge2 : q11EdgeS000G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge10 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22573026039887015625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P02AtanP0 * (q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22573026039887015625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (22573026039887015625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P02AtanP0 * (q11EdgeS000G037082P02AtanDown ^ 2)) = q11EdgeS000G037082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02AtanDown ^ 2) 0 q11EdgeS000G037082P02AtanP0 q11EdgeS000G037082P02AtanP1 q11EdgeS000G037082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_abe55168f6d9dc22 : q11EdgeS000G037082P02AtanP2 = N3.frac (509541504597417283122036515468994140625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanP2_exact : (q11EdgeS000G037082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G037082P02AtanP2 = N3.frac (509541504597417283122036515468994140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abe55168f6d9dc22
  have hBridge2 : q11EdgeS000G037082P02AtanP1 = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_46719c3c171c874a
  have hBridge3 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge10 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22573026039887015625 : Int) * (22573026039887015625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (509541504597417283122036515468994140625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P02AtanP1 * (q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (509541504597417283122036515468994140625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (509541504597417283122036515468994140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (509541504597417283122036515468994140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P02AtanP1 * (q11EdgeS000G037082P02AtanDown ^ 2)) = q11EdgeS000G037082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02AtanDown ^ 2) 1 q11EdgeS000G037082P02AtanP1 q11EdgeS000G037082P02AtanP2 q11EdgeS000G037082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_844e263c47c916e5 : q11EdgeS000G037082P02AtanP3 = N3.frac (11501893651680709820226283943164726204508104740142822265625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanP3_exact : (q11EdgeS000G037082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G037082P02AtanP3 = N3.frac (11501893651680709820226283943164726204508104740142822265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_844e263c47c916e5
  have hBridge2 : q11EdgeS000G037082P02AtanP2 = N3.frac (509541504597417283122036515468994140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abe55168f6d9dc22
  have hBridge3 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge10 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (509541504597417283122036515468994140625 : Int) * (22573026039887015625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (11501893651680709820226283943164726204508104740142822265625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P02AtanP2 * (q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (11501893651680709820226283943164726204508104740142822265625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11501893651680709820226283943164726204508104740142822265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (11501893651680709820226283943164726204508104740142822265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P02AtanP2 * (q11EdgeS000G037082P02AtanDown ^ 2)) = q11EdgeS000G037082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02AtanDown ^ 2) 2 q11EdgeS000G037082P02AtanP2 q11EdgeS000G037082P02AtanP3 q11EdgeS000G037082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8d0168796f18bc60 : q11EdgeS000G037082P02AtanP4 = N3.frac (259632544907399818272100013442896615573940811578028889924545347690582275390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanP4_exact : (q11EdgeS000G037082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G037082P02AtanP4 = N3.frac (259632544907399818272100013442896615573940811578028889924545347690582275390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8d0168796f18bc60
  have hBridge2 : q11EdgeS000G037082P02AtanP3 = N3.frac (11501893651680709820226283943164726204508104740142822265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_844e263c47c916e5
  have hBridge3 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge10 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11501893651680709820226283943164726204508104740142822265625 : Int) * (22573026039887015625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (259632544907399818272100013442896615573940811578028889924545347690582275390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P02AtanP3 * (q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (259632544907399818272100013442896615573940811578028889924545347690582275390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259632544907399818272100013442896615573940811578028889924545347690582275390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (259632544907399818272100013442896615573940811578028889924545347690582275390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P02AtanP3 * (q11EdgeS000G037082P02AtanDown ^ 2)) = q11EdgeS000G037082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02AtanDown ^ 2) 3 q11EdgeS000G037082P02AtanP3 q11EdgeS000G037082P02AtanP4 q11EdgeS000G037082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b08d9662fb9ba44 : q11EdgeS000G037082P02AtanP5 = N3.frac (5860692196996871065731359407588268556422098212869342655255919410720299011887051165103912353515625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanP5_exact : (q11EdgeS000G037082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G037082P02AtanP5 = N3.frac (5860692196996871065731359407588268556422098212869342655255919410720299011887051165103912353515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4b08d9662fb9ba44
  have hBridge2 : q11EdgeS000G037082P02AtanP4 = N3.frac (259632544907399818272100013442896615573940811578028889924545347690582275390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8d0168796f18bc60
  have hBridge3 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge10 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259632544907399818272100013442896615573940811578028889924545347690582275390625 : Int) * (22573026039887015625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (5860692196996871065731359407588268556422098212869342655255919410720299011887051165103912353515625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P02AtanP4 * (q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (5860692196996871065731359407588268556422098212869342655255919410720299011887051165103912353515625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5860692196996871065731359407588268556422098212869342655255919410720299011887051165103912353515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (5860692196996871065731359407588268556422098212869342655255919410720299011887051165103912353515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P02AtanP4 * (q11EdgeS000G037082P02AtanDown ^ 2)) = q11EdgeS000G037082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02AtanDown ^ 2) 4 q11EdgeS000G037082P02AtanP4 q11EdgeS000G037082P02AtanP5 q11EdgeS000G037082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df5ea02a05f099de : q11EdgeS000G037082P02AtanP6 = N3.frac (132293557574573013720331459197771718162062501410357631872004952085765834232242074205031776815303601324558258056640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanP6_exact : (q11EdgeS000G037082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G037082P02AtanP6 = N3.frac (132293557574573013720331459197771718162062501410357631872004952085765834232242074205031776815303601324558258056640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_df5ea02a05f099de
  have hBridge2 : q11EdgeS000G037082P02AtanP5 = N3.frac (5860692196996871065731359407588268556422098212869342655255919410720299011887051165103912353515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4b08d9662fb9ba44
  have hBridge3 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4751107875 : Int) * (4751107875 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22573026039887015625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P02AtanDown ^ 2) = (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanDown) := pow_two q11EdgeS000G037082P02AtanDown
  have hBridge10 : (q11EdgeS000G037082P02AtanDown ^ 2) = N3.frac (22573026039887015625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5860692196996871065731359407588268556422098212869342655255919410720299011887051165103912353515625 : Int) * (22573026039887015625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (132293557574573013720331459197771718162062501410357631872004952085765834232242074205031776815303601324558258056640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P02AtanP5 * (q11EdgeS000G037082P02AtanDown ^ 2)) = N3.frac (132293557574573013720331459197771718162062501410357631872004952085765834232242074205031776815303601324558258056640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132293557574573013720331459197771718162062501410357631872004952085765834232242074205031776815303601324558258056640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (132293557574573013720331459197771718162062501410357631872004952085765834232242074205031776815303601324558258056640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P02AtanP5 * (q11EdgeS000G037082P02AtanDown ^ 2)) = q11EdgeS000G037082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P02AtanDown ^ 2) 5 q11EdgeS000G037082P02AtanP5 q11EdgeS000G037082P02AtanP6 q11EdgeS000G037082P02AtanP5_exact hBridge19
def q11EdgeS000G037082P02AtanSeries : QI := ⟨((215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Rat) / (1001 * 2 ^ 481)), ((215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS000G037082P02AtanShifted : QI := ⟨((215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Rat) / (1001 * 2 ^ 481)), ((215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS000G037082P02AtanPositive : QI := ⟨((915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321 : Rat) / (95462799072265625 * 2 ^ 481)), ((915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G037082P02AtanValue : QI := ⟨((1689115092605 : Rat) / 1099511627776), ((1689115092607 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_652dbc4515926184 : q11EdgeS000G037082P02AtanSeries.lo = N3.frac (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3ff21af4d69c251 : q11EdgeS000G037082P02AtanSeries.hi = N3.frac (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanSeries_exact : atser q11EdgeS000G037082P02AtanRatio = q11EdgeS000G037082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082P02AtanRatio q11EdgeS000G037082P02AtanDown q11EdgeS000G037082P02AtanUp q11EdgeS000G037082P02AtanH0 q11EdgeS000G037082P02AtanP6 q11EdgeS000G037082P02AtanSeries
    q11EdgeS000G037082P02AtanDown_exact q11EdgeS000G037082P02AtanUp_exact q11EdgeS000G037082P02AtanH0_exact q11EdgeS000G037082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P02AtanDown = N3.frac (4751107875) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G037082P02AtanUp = N3.frac (38008863001) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082P02AtanH0 = N3.frac (185104175511951348419826375868125151994620333810639254534403320849365424996585176620307282713077689870783630378273) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_40303003a1d2c46e
  have hBridge7 : q11EdgeS000G037082P02AtanP6 = N3.frac (132293557574573013720331459197771718162062501410357631872004952085765834232242074205031776815303601324558258056640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_df5ea02a05f099de
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4751107875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4751107875 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (4751107875 : Int) * (185104175511951348419826375868125151994620333810639254534403320849365424996585176620307282713077689870783630378273 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (879449905970214208094305900519759371127212625602856921002533076113571759453997680749007815817954777831887838711302079199875 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanH0) = N3.frac (879449905970214208094305900519759371127212625602856921002533076113571759453997680749007815817954777831887838711302079199875) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4751107875 : Int) * (132293557574573013720331459197771718162062501410357631872004952085765834232242074205031776815303601324558258056640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (628540963204319745249149843404774392612055676692948751353433719893679730426749897661860839452431360768969170749187469482421875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanP6) = N3.frac (628540963204319745249149843404774392612055676692948751353433719893679730426749897661860839452431360768969170749187469482421875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (628540963204319745249149843404774392612055676692948751353433719893679730426749897661860839452431360768969170749187469482421875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (628540963204319745249149843404774392612055676692948751353433719893679730426749897661860839452431360768969170749187469482421875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanP6) / (13 : Rat)) = N3.frac (628540963204319745249149843404774392612055676692948751353433719893679730426749897661860839452431360768969170749187469482421875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((879449905970214208094305900519759371127212625602856921002533076113571759453997680749007815817954777831887838711302079199875 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (628540963204319745249149843404774392612055676692948751353433719893679730426749897661860839452431360768969170749187469482421875 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanH0) - ((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanP6) / (13 : Rat))) = N3.frac (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((879449905970214208094305900519759371127212625602856921002533076113571759453997680749007815817954777831887838711302079199875 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (628540963204319745249149843404774392612055676692948751353433719893679730426749897661860839452431360768969170749187469482421875 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (215960407484463234788407754852409737620316598426613266326748395854036275477648268380148130890482056005469533747814683234589459885996024525863860375 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanH0) + ((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanP6) / (13 : Rat))) = N3.frac (215960407484463234788407754852409737620316598426613266326748395854036275477648268380148130890482056005469533747814683234589459885996024525863860375) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38008863001 : Int) * 137438953472 - (4751107875 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G037082P02AtanUp - q11EdgeS000G037082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((215960407484463234788407754852409737620316598426613266326748395854036275477648268380148130890482056005469533747814683234589459885996024525863860375 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanH0) + ((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P02AtanUp - q11EdgeS000G037082P02AtanDown)) = N3.frac (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082P02AtanSeries.lo = N3.frac (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_652dbc4515926184
  have hBridge52 : q11EdgeS000G037082P02AtanSeries.hi = N3.frac (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3ff21af4d69c251
  have hInt53 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanH0) - ((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanP6) / (13 : Rat))) = q11EdgeS000G037082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanH0) + ((q11EdgeS000G037082P02AtanDown * q11EdgeS000G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P02AtanUp - q11EdgeS000G037082P02AtanDown)) = q11EdgeS000G037082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2f6c46882ceadb7e : q11EdgeS000G037082P02AtanShifted.lo = N3.frac (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0012ca80aa69f31f : q11EdgeS000G037082P02AtanShifted.hi = N3.frac (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanShifted_exact : atanS q11EdgeS000G037082P02AtanReduced = q11EdgeS000G037082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082P02AtanReduced q11EdgeS000G037082P02AtanRatio q11EdgeS000G037082P02AtanIndex q11EdgeS000G037082P02AtanSeries q11EdgeS000G037082P02AtanShifted
    q11EdgeS000G037082P02AtanIndex_exact q11EdgeS000G037082P02AtanRatio_exact q11EdgeS000G037082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P02AtanSeries.lo = N3.frac (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_652dbc4515926184
  have hBridge5 : q11EdgeS000G037082P02AtanSeries.hi = N3.frac (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3ff21af4d69c251
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082P02AtanSeries.lo) = N3.frac (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082P02AtanSeries.hi) = N3.frac (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082P02AtanShifted.lo = N3.frac (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2f6c46882ceadb7e
  have hBridge17 : q11EdgeS000G037082P02AtanShifted.hi = N3.frac (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0012ca80aa69f31f
  have hInt18 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082P02AtanSeries.lo) = q11EdgeS000G037082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082P02AtanSeries.hi) = q11EdgeS000G037082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6e982131479aeb18 : q11EdgeS000G037082P02AtanPositive.lo = N3.frac (915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80c7b7f5e9319064 : q11EdgeS000G037082P02AtanPositive.hi = N3.frac (915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P02AtanPositive_exact : atanP q11EdgeS000G037082P02AtanMagnitude = q11EdgeS000G037082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082P02AtanMagnitude q11EdgeS000G037082P02AtanReduced q11EdgeS000G037082P02AtanShifted q11EdgeS000G037082P02AtanPositive
    q11EdgeS000G037082P02AtanReduced_exact q11EdgeS000G037082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P02AtanMagnitude = N3.frac (2382327272879863559381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (2382327272879863559381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2299972936054863559380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082P02AtanShifted.lo = N3.frac (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2f6c46882ceadb7e
  have hBridge24 : q11EdgeS000G037082P02AtanShifted.hi = N3.frac (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0012ca80aa69f31f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (215960407490147340749500743113658746461690758886675727280248437872331366800928111562972438087743909456754512881614083891838463355616869340162635927 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321 : Int) * 100000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P02AtanShifted.hi) = N3.frac (915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (215960407484463234691612446518944496851947522542278009864491821643322167769219475516521452404762571765542964472140253676168207590621154225570891625 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047 : Int) * 200000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P02AtanShifted.lo) = N3.frac (915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082P02AtanPositive.lo = N3.frac (915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e982131479aeb18
  have hBridge46 : q11EdgeS000G037082P02AtanPositive.hi = N3.frac (915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_80c7b7f5e9319064
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P02AtanShifted.hi) = q11EdgeS000G037082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P02AtanShifted.lo) = q11EdgeS000G037082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082P02AtanValue_exact : atanI q11EdgeS000G037082P02AtanArgument = q11EdgeS000G037082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082P02AtanArgument q11EdgeS000G037082P02AtanMagnitude q11EdgeS000G037082P02AtanPositive q11EdgeS000G037082P02AtanValue
    q11EdgeS000G037082P02AtanMagnitude_exact q11EdgeS000G037082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P02AtanArgument = N3.frac (2382327272879863559381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (2382327272879863559381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382327272879863559381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P02AtanPositive.lo = N3.frac (915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e982131479aeb18
  have hBridge10 : q11EdgeS000G037082P02AtanPositive.hi = N3.frac (915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_80c7b7f5e9319064
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1689115092605 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102003712358628409556694874010845864518920249080015325651091915009239504963688039520570997803614188819239434364257483529295124575105495823617428599329765873156096 rfl
  have hInt13 : (915633122143668000900491967114968988164738388685737059908343480176949510165558893588868414711890505183812869928333890240357718892025175916704248394695344749015321 : Int) * 1099511627776 < ((1689115092605 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 494017996867275716346049195474429303338125256597710680286487452930708979563630034847033526649845639201044599993295622686819572624709791497777771400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G037082P02AtanPositive.lo) = N3.frac (1689115092605) 1099511627776 := root129_rdn_cert (1689115092605 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1689115092607 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102003725785016131167897716287385962492619588465588969697575389729357155004938771705829617878291781718428560537407359028482755655331969626048707045711621990121471 rfl
  have hInt17 : (915633122144210079499385800235637144964614890209196238082963162835820737453977548718520529273788468855365128658377242829676959781147280123721687143870385541091047 : Int) * 1099511627776 ≤ (1689115092607 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 494017983440887994734846353197889205364425917212137036240003978210591329522379302661774906575168046301855473820145747187631941544483317695346492954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G037082P02AtanPositive.hi) = N3.frac (1689115092607) 1099511627776 := root129_rup_cert (1689115092607 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082P02AtanValue.lo = N3.frac (1689115092605) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G037082P02AtanValue.hi = N3.frac (1689115092607) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689115092605 : Int) * 1099511627776 = (1689115092605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082P02AtanPositive.lo) = q11EdgeS000G037082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689115092607 : Int) * 1099511627776 = (1689115092607 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082P02AtanPositive.hi) = q11EdgeS000G037082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082P02 : EV := ⟨⟨((-632720254841 : Rat) / 1099511627776), ((-316360127419 : Rat) / 549755813888)⟩, ⟨((1417719255735 : Rat) / 2199023255552), ((1417719255737 : Rat) / 2199023255552)⟩, ⟨((1689115092605 : Rat) / 1099511627776), ((1689115092607 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G037082P02AtU_exact : edge q11EdgeS000G037082P02U q11EdgeS000G037082Y = q11EdgeS000G037082P02 := by
  refine q11Edge082_exact q11EdgeS000G037082P02U q11EdgeS000G037082Y q11EdgeS000G037082P02LogArgument q11EdgeS000G037082P02AtanArgument q11EdgeS000G037082P02LogValue q11EdgeS000G037082P02AtanValue q11EdgeS000G037082P02
    q11EdgeS000G037082P02LogArgument_exact q11EdgeS000G037082P02AtanArgument_exact q11EdgeS000G037082P02LogValue_exact q11EdgeS000G037082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P02U = N3.frac (2382327272879863559381) (1251034646447456845000) := rfl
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
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (2382327272879863559381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382327272879863559381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082P02LogValue.lo = N3.frac (1417719255735) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082P02LogValue.hi = N3.frac (1417719255737) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1417719255735 : Int) * (2199023255552 : Int) = (1417719255735 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.lo) = N3.frac (1417719255735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1417719255737 : Int) * (2199023255552 : Int) = (1417719255737 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.hi) = N3.frac (1417719255737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082P02AtanValue.lo = N3.frac (1689115092605) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G037082P02AtanValue.hi = N3.frac (1689115092607) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1417719255735 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781303999817 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.lo) - (1 : Rat)) = N3.frac (-781303999817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382327272879863559381 : Int) * (-781303999817 : Int) * (2751054281039231862602926653440000 : Int) = (-1861321827174163027461597792633277 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1861321827174163027461597792633277) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (1689115092605 : Int) * (4298522314123799785317072896 : Int) = (434706103976822614622265625 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082P02AtanValue.lo) = N3.frac (434706103976822614622265625) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1861321827174163027461597792633277 : Int) * 4298522314123799785317072896 + (434706103976822614622265625 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (-1583109920628996554103347792633277 : Int) * 2751054281039231862602926653440000 * 4298522314123799785317072896 := rfl
  have hBridge57 : ((q11EdgeS000G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P02AtanValue.lo)) = N3.frac (-1583109920628996554103347792633277) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1417719255737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781303999815 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.hi) - (1 : Rat)) = N3.frac (-781303999815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550210856207846372520585330688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382327272879863559381 : Int) * (-781303999815 : Int) * (550210856207846372520585330688000 : Int) = (-372264365433879674583167613102903 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.hi) - (1 : Rat))) = N3.frac (-372264365433879674583167613102903) (550210856207846372520585330688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (1689115092607 : Int) * (4298522314123799785317072896 : Int) = (434706103977337329227421875 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082P02AtanValue.hi) = N3.frac (434706103977337329227421875) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550210856207846372520585330688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550210856207846372520585330688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-372264365433879674583167613102903 : Int) * 4298522314123799785317072896 + (434706103977337329227421875 : Int) * 550210856207846372520585330688000) * (550210856207846372520585330688000 : Int) = (-316621984124780496442057613102903 : Int) * 550210856207846372520585330688000 * 4298522314123799785317072896 := rfl
  have hBridge77 : ((q11EdgeS000G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P02AtanValue.hi)) = N3.frac (-316621984124780496442057613102903) (550210856207846372520585330688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-632720254841 : Int) * 2751054281039231862602926653440000 ≤ (-1583109920628996554103347792633277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444655437344066147717193607938048 rfl
  have hInt80 : (-1583109920628996554103347792633277 : Int) * 1099511627776 < ((-632720254841 : Int)+1) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1306398843695165714885733045501951 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P02AtanValue.lo))) = N3.frac (-632720254841) 1099511627776 := root129_rdn_cert (-632720254841 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550210856207846372520585330688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-632720254838 : Int)-1) * 550210856207846372520585330688000 < (-316621984124780496442057613102903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308707630882334556810343478198271 rfl
  have hInt84 : (-316621984124780496442057613102903 : Int) * 1099511627776 ≤ (-632720254838 : Int) * 550210856207846372520585330688000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241503225325511815710241852489728 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P02AtanValue.hi))) = N3.frac (-632720254838) 1099511627776 := root129_rup_cert (-632720254838 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082P02.g.lo = N3.frac (-632720254841) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-632720254841 : Int) * 1099511627776 = (-632720254841 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P02AtanValue.lo))) = q11EdgeS000G037082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082P02.g.hi = N3.frac (-316360127419) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-632720254838 : Int) * 549755813888 = (-316360127419 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P02AtanValue.hi))) = q11EdgeS000G037082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082P02.l.lo = N3.frac (1417719255735) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1417719255735 : Int) * 2199023255552 = (1417719255735 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.lo) = q11EdgeS000G037082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082P02.l.hi = N3.frac (1417719255737) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1417719255737 : Int) * 2199023255552 = (1417719255737 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P02LogValue.hi) = q11EdgeS000G037082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082P02.a.lo = N3.frac (1689115092605) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689115092605 : Int) * 1099511627776 = (1689115092605 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G037082P02AtanValue.lo = q11EdgeS000G037082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082P02.a.hi = N3.frac (1689115092607) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689115092607 : Int) * 1099511627776 = (1689115092607 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G037082P02AtanValue.hi = q11EdgeS000G037082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082P02_exact : edge (q11EdgeS000G037082X - pinnedEdge 2) q11EdgeS000G037082Y = q11EdgeS000G037082P02 := by
  rw [q11EdgeS000G037082P02U_exact]
  exact q11EdgeS000G037082P02AtU_exact

end Li2Lean.P0.Q11Data
end
