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
def q11EdgeS000G037082P08U : Rat := ((1444051288044270925631 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082P08LogArgument : Rat := ((2092066359296203469439380440312225532748161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082P08AtanArgument : Rat := ((1444051288044270925631 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082P08U_exact : q11EdgeS000G037082X - pinnedEdge 8 = q11EdgeS000G037082P08U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 32 - (40 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (1444051288044270925631 : Int) * 1251034646447456845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G037082X - pinnedEdge 8) = N3.frac (1444051288044270925631) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082P08U = N3.frac (1444051288044270925631) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1444051288044270925631 : Int) * 1251034646447456845000 = (1444051288044270925631 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X - pinnedEdge 8) = q11EdgeS000G037082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082P08LogArgument_exact : q11EdgeS000G037082P08U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082P08LogArgument := by
  have hBridge1 : q11EdgeS000G037082P08U = N3.frac (1444051288044270925631) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1444051288044270925631 : Int) * (1444051288044270925631 : Int) * (1565087686611913347569921368137354025000000 : Int) = (2085284122502317918358755440312225532748161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082P08U * q11EdgeS000G037082P08U) = N3.frac (2085284122502317918358755440312225532748161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08U ^ 2) = (q11EdgeS000G037082P08U * q11EdgeS000G037082P08U) := pow_two q11EdgeS000G037082P08U
  have hBridge8 : (q11EdgeS000G037082P08U ^ 2) = N3.frac (2085284122502317918358755440312225532748161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2085284122502317918358755440312225532748161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (2092066359296203469439380440312225532748161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082P08U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (2092066359296203469439380440312225532748161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082P08LogArgument = N3.frac (2092066359296203469439380440312225532748161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2092066359296203469439380440312225532748161 : Int) * 1565087686611913347569921368137354025000000 = (2092066359296203469439380440312225532748161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082P08U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082P08AtanArgument_exact : q11EdgeS000G037082P08U / q11EdgeS000G037082Y = q11EdgeS000G037082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G037082P08U = N3.frac (1444051288044270925631) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1444051288044270925631 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (1444051288044270925631 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082P08U / q11EdgeS000G037082Y) = N3.frac (1444051288044270925631) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082P08AtanArgument = N3.frac (1444051288044270925631) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1444051288044270925631 : Int) * 82354336825000000000 = (1444051288044270925631 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082P08U / q11EdgeS000G037082Y) = q11EdgeS000G037082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082P08LogK : Int := 1
def q11EdgeS000G037082P08LogDown : Rat := ((734863390659 : Rat) / 1099511627776)
def q11EdgeS000G037082P08LogUp : Rat := ((183715847665 : Rat) / 274877906944)
def q11EdgeS000G037082P08LogY : Rat := ((-364648237117 : Rat) / 1834375018435)
theorem q11EdgeS000G037082P08LogK_exact : logRed q11EdgeS000G037082P08LogArgument = q11EdgeS000G037082P08LogK := by
  have hBridge1 : q11EdgeS000G037082P08LogArgument = N3.frac (2092066359296203469439380440312225532748161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (197228070558202474183565367013563990901441 : Int) * 2092066359296203469439380440312225532748161 + (-263636481874658813432577359947622101542817 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082P08LogArgument.num = (2092066359296203469439380440312225532748161 : Int) ∧ q11EdgeS000G037082P08LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (197228070558202474183565367013563990901441) (-263636481874658813432577359947622101542817) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2092066359296203469439380440312225532748161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2092066359296203469439380440312225532748161 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2092066359296203469439380440312225532748161 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2092066359296203469439380440312225532748161 : Int) * 1 * (1565087686611913347569921368137354025000000 : Int) = (2092066359296203469439380440312225532748161 : Int) * 1565087686611913347569921368137354025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082P08LogArgument / pow2z (0 : Int)) = N3.frac (2092066359296203469439380440312225532748161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt41 : (4 : Int) * 1565087686611913347569921368137354025000000 < (2092066359296203469439380440312225532748161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15848331440957018038455848387260498244482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G037082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G037082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2092066359296203469439380440312225532748161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G037082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G037082P08LogDown_exact : rdn (q11EdgeS000G037082P08LogArgument / pow2z q11EdgeS000G037082P08LogK) = q11EdgeS000G037082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P08LogArgument = N3.frac (2092066359296203469439380440312225532748161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3130175373223826695139842736274708050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2092066359296203469439380440312225532748161 : Int) * 1 * (3130175373223826695139842736274708050000000 : Int) = (2092066359296203469439380440312225532748161 : Int) * 1565087686611913347569921368137354025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P08LogArgument / pow2z q11EdgeS000G037082P08LogK) = N3.frac (2092066359296203469439380440312225532748161) (3130175373223826695139842736274708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3130175373223826695139842736274708050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734863390659 : Int) * 3130175373223826695139842736274708050000000 ≤ (2092066359296203469439380440312225532748161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616661502728708741766413096837190830519936 rfl
  have hInt18 : (2092066359296203469439380440312225532748161 : Int) * 1099511627776 < ((734863390659 : Int)+1) * 3130175373223826695139842736274708050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2513513870495117953373429639437517219480063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082P08LogArgument / pow2z q11EdgeS000G037082P08LogK)) = N3.frac (734863390659) 1099511627776 := root129_rdn_cert (734863390659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P08LogDown = N3.frac (734863390659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734863390659 : Int) * 1099511627776 = (734863390659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082P08LogArgument / pow2z q11EdgeS000G037082P08LogK)) = q11EdgeS000G037082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P08LogUp_exact : rup (q11EdgeS000G037082P08LogArgument / pow2z q11EdgeS000G037082P08LogK) = q11EdgeS000G037082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P08LogArgument = N3.frac (2092066359296203469439380440312225532748161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3130175373223826695139842736274708050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2092066359296203469439380440312225532748161 : Int) * 1 * (3130175373223826695139842736274708050000000 : Int) = (2092066359296203469439380440312225532748161 : Int) * 1565087686611913347569921368137354025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P08LogArgument / pow2z q11EdgeS000G037082P08LogK) = N3.frac (2092066359296203469439380440312225532748161) (3130175373223826695139842736274708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3130175373223826695139842736274708050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734863390660 : Int)-1) * 3130175373223826695139842736274708050000000 < (2092066359296203469439380440312225532748161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616661502728708741766413096837190830519935 rfl
  have hInt18 : (2092066359296203469439380440312225532748161 : Int) * 1099511627776 ≤ (734863390660 : Int) * 3130175373223826695139842736274708050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2513513870495117953373429639437517219480064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082P08LogArgument / pow2z q11EdgeS000G037082P08LogK)) = N3.frac (734863390660) 1099511627776 := root129_rup_cert (734863390660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P08LogUp = N3.frac (183715847665) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734863390660 : Int) * 274877906944 = (183715847665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082P08LogArgument / pow2z q11EdgeS000G037082P08LogK)) = q11EdgeS000G037082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P08LogY_exact : logCoordinate q11EdgeS000G037082P08LogDown = q11EdgeS000G037082P08LogY := by
  have hBridge1 : q11EdgeS000G037082P08LogDown = N3.frac (734863390659) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734863390659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364648237117 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082P08LogDown - (1 : Rat)) = N3.frac (-364648237117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734863390659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834375018435 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082P08LogDown + (1 : Rat)) = N3.frac (1834375018435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364648237117 : Int) * 1099511627776 * (1834375018435 : Int) = (-364648237117 : Int) * 1099511627776 * (1834375018435 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082P08LogDown - (1 : Rat)) / (q11EdgeS000G037082P08LogDown + (1 : Rat))) = N3.frac (-364648237117) (1834375018435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082P08LogDown = ((q11EdgeS000G037082P08LogDown - (1 : Rat)) / (q11EdgeS000G037082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082P08LogDown = N3.frac (-364648237117) (1834375018435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt23 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364648237117 : Int) * 1834375018435 = (-364648237117 : Int) * 1834375018435 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082P08LogDown = q11EdgeS000G037082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082P08LogH0 : Rat := ((302994969223580694498306768022602984023640010473492019268185044410807513517527480895501504300342741297682528096705247293307612 : Rat) / 298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125)
def q11EdgeS000G037082P08LogH1 : Rat := ((30337973412391864204823571157106718762092849518142648507887074382489611443498490668215065362752223783 : Rat) / 88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125)
def q11EdgeS000G037082P08LogH2 : Rat := ((5434486562816292547129845130022113269697347526485198294074177043767598210272 : Rat) / 26403530300402579799799427600765385230249538669853598733937966438691263078125)
def q11EdgeS000G037082P08LogH3 : Rat := ((1156519712880609842936661564515593833152877077272223 : Rat) / 7846676423061286955445648442647163175816105538733125)
def q11EdgeS000G037082P08LogH4 : Rat := ((38210963822335295196586676 : Rat) / 333128239117582252395073275)
def q11EdgeS000G037082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P08LogP1 : Rat := ((132968336832535856471689 : Rat) / 3364931708258406589849225)
def q11EdgeS000G037082P08LogP2 : Rat := ((17680578600010711683866587190056746984058512721 : Rat) / 11322765401242838319546390249130105592808233100625)
def q11EdgeS000G037082P08LogP3 : Rat := ((2350957130680349562454432044818284531567154147185451426428199982855769 : Rat) / 38100332323813246464357038384942835830085914386513129486201971773003265625)
def q11EdgeS000G037082P08LogP4 : Rat := ((312602859631156737537083208195274164728213432934860071402353341775141025076888190666518823841 : Rat) / 128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625)
def q11EdgeS000G037082P08LogP5 : Rat := ((41566282334249574624018941499430759597908465707304793312820698092670360298740333032656809529148671889879740394737449 : Rat) / 431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625)
def q11EdgeS000G037082P08LogP6 : Rat := ((5526999430296782209952130158863988277221299216913317282885183526345897919473932979211998084180384221226888653498997052070868865524656581361 : Rat) / 1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625)
theorem q11EdgeS000G037082P08LogH6_exact : hsum (q11EdgeS000G037082P08LogY ^ 2) 6 0 = q11EdgeS000G037082P08LogH6 := by
  have hBridge1 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt2 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge6 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge8 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082P08LogH5_exact : hsum (q11EdgeS000G037082P08LogY ^ 2) 5 1 = q11EdgeS000G037082P08LogH5 := by
  have hBridge1 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt2 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge6 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge8 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132968336832535856471689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3364931708258406589849225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH6)) = q11EdgeS000G037082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 5 0 q11EdgeS000G037082P08LogH6 q11EdgeS000G037082P08LogH5 q11EdgeS000G037082P08LogH6_exact hBridge32
theorem q11EdgeS000G037082P08LogH4_exact : hsum (q11EdgeS000G037082P08LogY ^ 2) 4 2 = q11EdgeS000G037082P08LogH4 := by
  have hBridge1 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt2 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge6 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge8 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P08LogH4 = N3.frac (38210963822335295196586676) (333128239117582252395073275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37014248790842472488341475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132968336832535856471689 : Int) * (1 : Int) * (37014248790842472488341475 : Int) = (132968336832535856471689 : Int) * 3364931708258406589849225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH5) = N3.frac (132968336832535856471689) (37014248790842472488341475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37014248790842472488341475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333128239117582252395073275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37014248790842472488341475 + (132968336832535856471689 : Int) * 9) * (333128239117582252395073275 : Int) = (38210963822335295196586676 : Int) * 9 * 37014248790842472488341475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH5)) = N3.frac (38210963822335295196586676) (333128239117582252395073275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333128239117582252395073275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333128239117582252395073275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38210963822335295196586676 : Int) * 333128239117582252395073275 = (38210963822335295196586676 : Int) * 333128239117582252395073275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH5)) = q11EdgeS000G037082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 4 1 q11EdgeS000G037082P08LogH5 q11EdgeS000G037082P08LogH4 q11EdgeS000G037082P08LogH5_exact hBridge32
theorem q11EdgeS000G037082P08LogH3_exact : hsum (q11EdgeS000G037082P08LogY ^ 2) 3 3 = q11EdgeS000G037082P08LogH3 := by
  have hBridge1 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt2 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge6 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge8 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P08LogH3 = N3.frac (1156519712880609842936661564515593833152877077272223) (7846676423061286955445648442647163175816105538733125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P08LogH4 = N3.frac (38210963822335295196586676) (333128239117582252395073275) := rfl
  have hInt19 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333128239117582252395073275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1120953774723040993635092634663880453688015076961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132968336832535856471689 : Int) * (38210963822335295196586676 : Int) * (1120953774723040993635092634663880453688015076961875 : Int) = (5080848308224121328795561407387625637837428615764 : Int) * 3364931708258406589849225 * 333128239117582252395073275 := rfl
  have hBridge23 : ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH4) = N3.frac (5080848308224121328795561407387625637837428615764) (1120953774723040993635092634663880453688015076961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1120953774723040993635092634663880453688015076961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7846676423061286955445648442647163175816105538733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1120953774723040993635092634663880453688015076961875 + (5080848308224121328795561407387625637837428615764 : Int) * 7) * (7846676423061286955445648442647163175816105538733125 : Int) = (1156519712880609842936661564515593833152877077272223 : Int) * 7 * 1120953774723040993635092634663880453688015076961875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH4)) = N3.frac (1156519712880609842936661564515593833152877077272223) (7846676423061286955445648442647163175816105538733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7846676423061286955445648442647163175816105538733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7846676423061286955445648442647163175816105538733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1156519712880609842936661564515593833152877077272223 : Int) * 7846676423061286955445648442647163175816105538733125 = (1156519712880609842936661564515593833152877077272223 : Int) * 7846676423061286955445648442647163175816105538733125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH4)) = q11EdgeS000G037082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 3 2 q11EdgeS000G037082P08LogH4 q11EdgeS000G037082P08LogH3 q11EdgeS000G037082P08LogH4_exact hBridge32
theorem q11EdgeS000G037082P08LogH2_exact : hsum (q11EdgeS000G037082P08LogY ^ 2) 2 4 = q11EdgeS000G037082P08LogH2 := by
  have hBridge1 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt2 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge6 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge8 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P08LogH2 = N3.frac (5434486562816292547129845130022113269697347526485198294074177043767598210272) (26403530300402579799799427600765385230249538669853598733937966438691263078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P08LogH3 = N3.frac (1156519712880609842936661564515593833152877077272223) (7846676423061286955445648442647163175816105538733125) := rfl
  have hInt19 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7846676423061286955445648442647163175816105538733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26403530300402579799799427600765385230249538669853598733937966438691263078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132968336832535856471689 : Int) * (1156519712880609842936661564515593833152877077272223 : Int) * (26403530300402579799799427600765385230249538669853598733937966438691263078125 : Int) = (153780502735776587169959609869036223647439792514478547286583756029345594647 : Int) * 3364931708258406589849225 * 7846676423061286955445648442647163175816105538733125 := rfl
  have hBridge23 : ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH3) = N3.frac (153780502735776587169959609869036223647439792514478547286583756029345594647) (26403530300402579799799427600765385230249538669853598733937966438691263078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26403530300402579799799427600765385230249538669853598733937966438691263078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26403530300402579799799427600765385230249538669853598733937966438691263078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26403530300402579799799427600765385230249538669853598733937966438691263078125 + (153780502735776587169959609869036223647439792514478547286583756029345594647 : Int) * 5) * (26403530300402579799799427600765385230249538669853598733937966438691263078125 : Int) = (5434486562816292547129845130022113269697347526485198294074177043767598210272 : Int) * 5 * 26403530300402579799799427600765385230249538669853598733937966438691263078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH3)) = N3.frac (5434486562816292547129845130022113269697347526485198294074177043767598210272) (26403530300402579799799427600765385230249538669853598733937966438691263078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26403530300402579799799427600765385230249538669853598733937966438691263078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26403530300402579799799427600765385230249538669853598733937966438691263078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5434486562816292547129845130022113269697347526485198294074177043767598210272 : Int) * 26403530300402579799799427600765385230249538669853598733937966438691263078125 = (5434486562816292547129845130022113269697347526485198294074177043767598210272 : Int) * 26403530300402579799799427600765385230249538669853598733937966438691263078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH3)) = q11EdgeS000G037082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 2 3 q11EdgeS000G037082P08LogH3 q11EdgeS000G037082P08LogH2 q11EdgeS000G037082P08LogH3_exact hBridge32
theorem q11EdgeS000G037082P08LogH1_exact : hsum (q11EdgeS000G037082P08LogY ^ 2) 1 5 = q11EdgeS000G037082P08LogH1 := by
  have hBridge1 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt2 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge6 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge8 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P08LogH1 = N3.frac (30337973412391864204823571157106718762092849518142648507887074382489611443498490668215065362752223783) (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P08LogH2 = N3.frac (5434486562816292547129845130022113269697347526485198294074177043767598210272) (26403530300402579799799427600765385230249538669853598733937966438691263078125) := rfl
  have hInt19 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26403530300402579799799427600765385230249538669853598733937966438691263078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132968336832535856471689 : Int) * (5434486562816292547129845130022113269697347526485198294074177043767598210272 : Int) * (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 : Int) = (722614639796446818739204501676164218408696413661893415755191372586238115498607284042562145036989408 : Int) * 3364931708258406589849225 * 26403530300402579799799427600765385230249538669853598733937966438691263078125 := rfl
  have hBridge23 : ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH2) = N3.frac (722614639796446818739204501676164218408696413661893415755191372586238115498607284042562145036989408) (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 + (722614639796446818739204501676164218408696413661893415755191372586238115498607284042562145036989408 : Int) * 3) * (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 : Int) = (30337973412391864204823571157106718762092849518142648507887074382489611443498490668215065362752223783 : Int) * 3 * 88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH2)) = N3.frac (30337973412391864204823571157106718762092849518142648507887074382489611443498490668215065362752223783) (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30337973412391864204823571157106718762092849518142648507887074382489611443498490668215065362752223783 : Int) * 88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 = (30337973412391864204823571157106718762092849518142648507887074382489611443498490668215065362752223783 : Int) * 88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH2)) = q11EdgeS000G037082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 1 4 q11EdgeS000G037082P08LogH2 q11EdgeS000G037082P08LogH1 q11EdgeS000G037082P08LogH2_exact hBridge32
theorem q11EdgeS000G037082P08LogH0_exact : hsum (q11EdgeS000G037082P08LogY ^ 2) 0 6 = q11EdgeS000G037082P08LogH0 := by
  have hBridge1 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt2 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge6 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge8 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P08LogH0 = N3.frac (302994969223580694498306768022602984023640010473492019268185044410807513517527480895501504300342741297682528096705247293307612) (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P08LogH1 = N3.frac (30337973412391864204823571157106718762092849518142648507887074382489611443498490668215065362752223783) (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125) := rfl
  have hInt19 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132968336832535856471689 : Int) * (30337973412391864204823571157106718762092849518142648507887074382489611443498490668215065362752223783 : Int) * (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 : Int) = (4033989867515438641754343444454332145383244121400571673965518658531947125326958625286639226759200575399704196974696931979487 : Int) * 3364931708258406589849225 * 88846076317786252158253099966291663631052459313442265276395649029710119983999650152517509653145703125 := rfl
  have hBridge23 : ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH1) = N3.frac (4033989867515438641754343444454332145383244121400571673965518658531947125326958625286639226759200575399704196974696931979487) (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 + (4033989867515438641754343444454332145383244121400571673965518658531947125326958625286639226759200575399704196974696931979487 : Int) * 1) * (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 : Int) = (302994969223580694498306768022602984023640010473492019268185044410807513517527480895501504300342741297682528096705247293307612 : Int) * 1 * 298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH1)) = N3.frac (302994969223580694498306768022602984023640010473492019268185044410807513517527480895501504300342741297682528096705247293307612) (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302994969223580694498306768022602984023640010473492019268185044410807513517527480895501504300342741297682528096705247293307612 : Int) * 298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 = (302994969223580694498306768022602984023640010473492019268185044410807513517527480895501504300342741297682528096705247293307612 : Int) * 298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P08LogY ^ 2) * q11EdgeS000G037082P08LogH1)) = q11EdgeS000G037082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 0 5 q11EdgeS000G037082P08LogH1 q11EdgeS000G037082P08LogH0 q11EdgeS000G037082P08LogH1_exact hBridge32
theorem q11EdgeS000G037082P08LogP0_exact : (q11EdgeS000G037082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P08LogP0 := by
  have hBridge1 : q11EdgeS000G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082P08LogP1_exact : (q11EdgeS000G037082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P08LogP1 := by
  have hBridge1 : q11EdgeS000G037082P08LogP1 = N3.frac (132968336832535856471689) (3364931708258406589849225) := rfl
  have hBridge2 : q11EdgeS000G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt4 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge8 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge10 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132968336832535856471689 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1 * 3364931708258406589849225 := rfl
  have hBridge15 : (q11EdgeS000G037082P08LogP0 * (q11EdgeS000G037082P08LogY ^ 2)) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132968336832535856471689 : Int) * 3364931708258406589849225 = (132968336832535856471689 : Int) * 3364931708258406589849225 := rfl
  have hBridge19 : (q11EdgeS000G037082P08LogP0 * (q11EdgeS000G037082P08LogY ^ 2)) = q11EdgeS000G037082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 0 q11EdgeS000G037082P08LogP0 q11EdgeS000G037082P08LogP1 q11EdgeS000G037082P08LogP0_exact hBridge19
theorem q11EdgeS000G037082P08LogP2_exact : (q11EdgeS000G037082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P08LogP2 := by
  have hBridge1 : q11EdgeS000G037082P08LogP2 = N3.frac (17680578600010711683866587190056746984058512721) (11322765401242838319546390249130105592808233100625) := rfl
  have hBridge2 : q11EdgeS000G037082P08LogP1 = N3.frac (132968336832535856471689) (3364931708258406589849225) := rfl
  have hBridge3 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt4 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge8 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge10 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge9.trans hBridge8
  have hInt11 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11322765401242838319546390249130105592808233100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132968336832535856471689 : Int) * (132968336832535856471689 : Int) * (11322765401242838319546390249130105592808233100625 : Int) = (17680578600010711683866587190056746984058512721 : Int) * 3364931708258406589849225 * 3364931708258406589849225 := rfl
  have hBridge15 : (q11EdgeS000G037082P08LogP1 * (q11EdgeS000G037082P08LogY ^ 2)) = N3.frac (17680578600010711683866587190056746984058512721) (11322765401242838319546390249130105592808233100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11322765401242838319546390249130105592808233100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11322765401242838319546390249130105592808233100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17680578600010711683866587190056746984058512721 : Int) * 11322765401242838319546390249130105592808233100625 = (17680578600010711683866587190056746984058512721 : Int) * 11322765401242838319546390249130105592808233100625 := rfl
  have hBridge19 : (q11EdgeS000G037082P08LogP1 * (q11EdgeS000G037082P08LogY ^ 2)) = q11EdgeS000G037082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 1 q11EdgeS000G037082P08LogP1 q11EdgeS000G037082P08LogP2 q11EdgeS000G037082P08LogP1_exact hBridge19
theorem q11EdgeS000G037082P08LogP3_exact : (q11EdgeS000G037082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P08LogP3 := by
  have hBridge1 : q11EdgeS000G037082P08LogP3 = N3.frac (2350957130680349562454432044818284531567154147185451426428199982855769) (38100332323813246464357038384942835830085914386513129486201971773003265625) := rfl
  have hBridge2 : q11EdgeS000G037082P08LogP2 = N3.frac (17680578600010711683866587190056746984058512721) (11322765401242838319546390249130105592808233100625) := rfl
  have hBridge3 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt4 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge8 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge10 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge9.trans hBridge8
  have hInt11 : (11322765401242838319546390249130105592808233100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38100332323813246464357038384942835830085914386513129486201971773003265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17680578600010711683866587190056746984058512721 : Int) * (132968336832535856471689 : Int) * (38100332323813246464357038384942835830085914386513129486201971773003265625 : Int) = (2350957130680349562454432044818284531567154147185451426428199982855769 : Int) * 11322765401242838319546390249130105592808233100625 * 3364931708258406589849225 := rfl
  have hBridge15 : (q11EdgeS000G037082P08LogP2 * (q11EdgeS000G037082P08LogY ^ 2)) = N3.frac (2350957130680349562454432044818284531567154147185451426428199982855769) (38100332323813246464357038384942835830085914386513129486201971773003265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38100332323813246464357038384942835830085914386513129486201971773003265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38100332323813246464357038384942835830085914386513129486201971773003265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2350957130680349562454432044818284531567154147185451426428199982855769 : Int) * 38100332323813246464357038384942835830085914386513129486201971773003265625 = (2350957130680349562454432044818284531567154147185451426428199982855769 : Int) * 38100332323813246464357038384942835830085914386513129486201971773003265625 := rfl
  have hBridge19 : (q11EdgeS000G037082P08LogP2 * (q11EdgeS000G037082P08LogY ^ 2)) = q11EdgeS000G037082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 2 q11EdgeS000G037082P08LogP2 q11EdgeS000G037082P08LogP3 q11EdgeS000G037082P08LogP2_exact hBridge19
theorem q11EdgeS000G037082P08LogP4_exact : (q11EdgeS000G037082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P08LogP4 := by
  have hBridge1 : q11EdgeS000G037082P08LogP4 = N3.frac (312602859631156737537083208195274164728213432934860071402353341775141025076888190666518823841) (128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625) := rfl
  have hBridge2 : q11EdgeS000G037082P08LogP3 = N3.frac (2350957130680349562454432044818284531567154147185451426428199982855769) (38100332323813246464357038384942835830085914386513129486201971773003265625) := rfl
  have hBridge3 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt4 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge8 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge10 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge9.trans hBridge8
  have hInt11 : (38100332323813246464357038384942835830085914386513129486201971773003265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2350957130680349562454432044818284531567154147185451426428199982855769 : Int) * (132968336832535856471689 : Int) * (128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625 : Int) = (312602859631156737537083208195274164728213432934860071402353341775141025076888190666518823841 : Int) * 38100332323813246464357038384942835830085914386513129486201971773003265625 * 3364931708258406589849225 := rfl
  have hBridge15 : (q11EdgeS000G037082P08LogP3 * (q11EdgeS000G037082P08LogY ^ 2)) = N3.frac (312602859631156737537083208195274164728213432934860071402353341775141025076888190666518823841) (128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312602859631156737537083208195274164728213432934860071402353341775141025076888190666518823841 : Int) * 128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625 = (312602859631156737537083208195274164728213432934860071402353341775141025076888190666518823841 : Int) * 128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625 := rfl
  have hBridge19 : (q11EdgeS000G037082P08LogP3 * (q11EdgeS000G037082P08LogY ^ 2)) = q11EdgeS000G037082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 3 q11EdgeS000G037082P08LogP3 q11EdgeS000G037082P08LogP4 q11EdgeS000G037082P08LogP3_exact hBridge19
theorem q11EdgeS000G037082P08LogP5_exact : (q11EdgeS000G037082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P08LogP5 := by
  have hBridge1 : q11EdgeS000G037082P08LogP5 = N3.frac (41566282334249574624018941499430759597908465707304793312820698092670360298740333032656809529148671889879740394737449) (431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625) := rfl
  have hBridge2 : q11EdgeS000G037082P08LogP4 = N3.frac (312602859631156737537083208195274164728213432934860071402353341775141025076888190666518823841) (128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625) := rfl
  have hBridge3 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt4 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge8 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge10 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge9.trans hBridge8
  have hInt11 : (128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312602859631156737537083208195274164728213432934860071402353341775141025076888190666518823841 : Int) * (132968336832535856471689 : Int) * (431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625 : Int) = (41566282334249574624018941499430759597908465707304793312820698092670360298740333032656809529148671889879740394737449 : Int) * 128205016331581893446252669504028374647983346772643961437800359350231053367964863134945901375390625 * 3364931708258406589849225 := rfl
  have hBridge15 : (q11EdgeS000G037082P08LogP4 * (q11EdgeS000G037082P08LogY ^ 2)) = N3.frac (41566282334249574624018941499430759597908465707304793312820698092670360298740333032656809529148671889879740394737449) (431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41566282334249574624018941499430759597908465707304793312820698092670360298740333032656809529148671889879740394737449 : Int) * 431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625 = (41566282334249574624018941499430759597908465707304793312820698092670360298740333032656809529148671889879740394737449 : Int) * 431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625 := rfl
  have hBridge19 : (q11EdgeS000G037082P08LogP4 * (q11EdgeS000G037082P08LogY ^ 2)) = q11EdgeS000G037082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 4 q11EdgeS000G037082P08LogP4 q11EdgeS000G037082P08LogP5 q11EdgeS000G037082P08LogP4_exact hBridge19
theorem q11EdgeS000G037082P08LogP6_exact : (q11EdgeS000G037082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P08LogP6 := by
  have hBridge1 : q11EdgeS000G037082P08LogP6 = N3.frac (5526999430296782209952130158863988277221299216913317282885183526345897919473932979211998084180384221226888653498997052070868865524656581361) (1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625) := rfl
  have hBridge2 : q11EdgeS000G037082P08LogP5 = N3.frac (41566282334249574624018941499430759597908465707304793312820698092670360298740333032656809529148671889879740394737449) (431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625) := rfl
  have hBridge3 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hInt4 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge8 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge10 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge9.trans hBridge8
  have hInt11 : (431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41566282334249574624018941499430759597908465707304793312820698092670360298740333032656809529148671889879740394737449 : Int) * (132968336832535856471689 : Int) * (1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625 : Int) = (5526999430296782209952130158863988277221299216913317282885183526345897919473932979211998084180384221226888653498997052070868865524656581361 : Int) * 431401124611926776127781276447544952205276719122787081665540441200974843278788632424552474853655902918157033044344228515625 * 3364931708258406589849225 := rfl
  have hBridge15 : (q11EdgeS000G037082P08LogP5 * (q11EdgeS000G037082P08LogY ^ 2)) = N3.frac (5526999430296782209952130158863988277221299216913317282885183526345897919473932979211998084180384221226888653498997052070868865524656581361) (1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5526999430296782209952130158863988277221299216913317282885183526345897919473932979211998084180384221226888653498997052070868865524656581361 : Int) * 1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625 = (5526999430296782209952130158863988277221299216913317282885183526345897919473932979211998084180384221226888653498997052070868865524656581361 : Int) * 1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625 := rfl
  have hBridge19 : (q11EdgeS000G037082P08LogP5 * (q11EdgeS000G037082P08LogY ^ 2)) = q11EdgeS000G037082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08LogY ^ 2) 5 q11EdgeS000G037082P08LogP5 q11EdgeS000G037082P08LogP6 q11EdgeS000G037082P08LogP5_exact hBridge19
def q11EdgeS000G037082P08LogPositive : QI := ⟨((319089723091 : Rat) / 1099511627776), ((9971553955 : Rat) / 34359738368)⟩
theorem q11EdgeS000G037082P08LogPositive_exact : logPos q11EdgeS000G037082P08LogArgument q11EdgeS000G037082P08LogK = q11EdgeS000G037082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082P08LogArgument q11EdgeS000G037082P08LogK q11EdgeS000G037082P08LogDown q11EdgeS000G037082P08LogUp q11EdgeS000G037082P08LogY q11EdgeS000G037082P08LogH0 q11EdgeS000G037082P08LogP6 q11EdgeS000G037082P08LogPositive
    q11EdgeS000G037082P08LogDown_exact q11EdgeS000G037082P08LogUp_exact q11EdgeS000G037082P08LogY_exact q11EdgeS000G037082P08LogH0_exact q11EdgeS000G037082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P08LogDown = N3.frac (734863390659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082P08LogUp = N3.frac (183715847665) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G037082P08LogY = N3.frac (-364648237117) (1834375018435) := rfl
  have hBridge7 : q11EdgeS000G037082P08LogH0 = N3.frac (302994969223580694498306768022602984023640010473492019268185044410807513517527480895501504300342741297682528096705247293307612) (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125) := rfl
  have hBridge8 : q11EdgeS000G037082P08LogP6 = N3.frac (5526999430296782209952130158863988277221299216913317282885183526345897919473932979211998084180384221226888653498997052070868865524656581361) (1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734863390659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734863390658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834375018435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834375018434 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364648237117 : Int) * 1 < (0 : Int) * 1834375018435 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364648237116 rfl
  have hBridge16 : q11EdgeS000G037082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082P08LogY) = N3.frac (364648237117) (1834375018435) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364648237117) (1834375018435))
  have hInt18 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364648237117 : Int) * (302994969223580694498306768022602984023640010473492019268185044410807513517527480895501504300342741297682528096705247293307612 : Int) * (548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 : Int) = (-110486581382698370475202103700912046133804045272586281285112272888545313746584543589146520038741575113087126787995389721468156547797034604 : Int) * 1834375018435 * 298960979356065255856552424578148651878256766352091447594219525752275566392200522270214865073583540722282823899730550361328125 := rfl
  have hBridge22 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0) = N3.frac (-110486581382698370475202103700912046133804045272586281285112272888545313746584543589146520038741575113087126787995389721468156547797034604) (548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-110486581382698370475202103700912046133804045272586281285112272888545313746584543589146520038741575113087126787995389721468156547797034604 : Int) * (548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 : Int) = (-220973162765396740950404207401824092267608090545172562570224545777090627493169087178293040077483150226174253575990779442936313095594069208 : Int) * 1 * 548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) = N3.frac (-220973162765396740950404207401824092267608090545172562570224545777090627493169087178293040077483150226174253575990779442936313095594069208) (548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2662843572728397145397367719290266387250284147629815642622898148003446686502559659479336059641614563002450209377787109006576141145147285124101699711727294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364648237117 : Int) * (5526999430296782209952130158863988277221299216913317282885183526345897919473932979211998084180384221226888653498997052070868865524656581361 : Int) * (2662843572728397145397367719290266387250284147629815642622898148003446686502559659479336059641614563002450209377787109006576141145147285124101699711727294921875 : Int) = (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237 : Int) * 1834375018435 * 1451635323185008497434677243792567712672871340105176143255319085296975454338844106980712748185172088699858400924509703830045520157142416914306640625 := rfl
  have hBridge32 : ((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) = N3.frac (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237) (2662843572728397145397367719290266387250284147629815642622898148003446686502559659479336059641614563002450209377787109006576141145147285124101699711727294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834375018435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364648237117 : Int) * (-364648237117 : Int) * (3364931708258406589849225 : Int) = (132968336832535856471689 : Int) * 1834375018435 * 1834375018435 := rfl
  have hBridge37 : (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) = N3.frac (132968336832535856471689) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082P08LogY ^ 2) = (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogY) := pow_two q11EdgeS000G037082P08LogY
  have hBridge39 : (q11EdgeS000G037082P08LogY ^ 2) = N3.frac (132968336832535856471689) (3364931708258406589849225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3364931708258406589849225 - (132968336832535856471689 : Int) * 1) * (3364931708258406589849225 : Int) = (3231963371425870733377536 : Int) * 1 * 3364931708258406589849225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2)) = N3.frac (3231963371425870733377536) (3364931708258406589849225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2662843572728397145397367719290266387250284147629815642622898148003446686502559659479336059641614563002450209377787109006576141145147285124101699711727294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3364931708258406589849225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2557618887115338649808731783146060937713498117630187248947836110786449961750119107045393533256433136153891393484018755113975248447859810016503110041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3231963371425870733377536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237 : Int) * 3364931708258406589849225 * (2557618887115338649808731783146060937713498117630187248947836110786449961750119107045393533256433136153891393484018755113975248447859810016503110041600000000000 : Int) = (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237 : Int) * 2662843572728397145397367719290266387250284147629815642622898148003446686502559659479336059641614563002450209377787109006576141145147285124101699711727294921875 * (3231963371425870733377536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))) = N3.frac (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237) (2557618887115338649808731783146060937713498117630187248947836110786449961750119107045393533256433136153891393484018755113975248447859810016503110041600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2557618887115338649808731783146060937713498117630187248947836110786449961750119107045393533256433136153891393484018755113975248447859810016503110041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1278809443557669324904365891573030468856749058815093624473918055393224980875059553522696766628216568076945696742009377556987624223929905008251555020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237 : Int) * (1278809443557669324904365891573030468856749058815093624473918055393224980875059553522696766628216568076945696742009377556987624223929905008251555020800000000000 : Int) = (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237 : Int) * 1 * 2557618887115338649808731783146060937713498117630187248947836110786449961750119107045393533256433136153891393484018755113975248447859810016503110041600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2)))) = N3.frac (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237) (1278809443557669324904365891573030468856749058815093624473918055393224980875059553522696766628216568076945696742009377556987624223929905008251555020800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G037082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G037082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G037082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183715847665 : Int) * 1099511627776 - (734863390659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G037082P08LogUp - q11EdgeS000G037082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734863390659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734863390659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734863390659 : Int) = (1 : Int) * 1099511627776 * (734863390659 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082P08LogUp - q11EdgeS000G037082P08LogDown) / q11EdgeS000G037082P08LogDown) = N3.frac (1) (734863390659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1278809443557669324904365891573030468856749058815093624473918055393224980875059553522696766628216568076945696742009377556987624223929905008251555020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19693665430788107603527234730224669220393935505752441816898338053055664705475917124249530206074535148384963729826944414377609413048520537127073947320320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-220973162765396740950404207401824092267608090545172562570224545777090627493169087178293040077483150226174253575990779442936313095594069208 : Int) * 1278809443557669324904365891573030468856749058815093624473918055393224980875059553522696766628216568076945696742009377556987624223929905008251555020800000000000 - (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237 : Int) * 548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375) * (19693665430788107603527234730224669220393935505752441816898338053055664705475917124249530206074535148384963729826944414377609413048520537127073947320320000000000 : Int) = (-7935301899102760287344586798609879687632202729321866551633465379385962296404056460529296243364339763682730694611690082045723205777949746104130270260321637279733 : Int) * 548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 * 1278809443557669324904365891573030468856749058815093624473918055393224980875059553522696766628216568076945696742009377556987624223929905008251555020800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))))) = N3.frac (-7935301899102760287344586798609879687632202729321866551633465379385962296404056460529296243364339763682730694611690082045723205777949746104130270260321637279733) (19693665430788107603527234730224669220393935505752441816898338053055664705475917124249530206074535148384963729826944414377609413048520537127073947320320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19693665430788107603527234730224669220393935505752441816898338053055664705475917124249530206074535148384963729826944414377609413048520537127073947320320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (961604757362700566578478258311751426777047632116818448090739162746858628197066265832496592093483161542234557120456270233281709621509791851907907584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7935301899102760287344586798609879687632202729321866551633465379385962296404056460529296243364339763682730694611690082045723205777949746104130270260321637279733 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19693665430788107603527234730224669220393935505752441816898338053055664705475917124249530206074535148384963729826944414377609413048520537127073947320320000000000) * (961604757362700566578478258311751426777047632116818448090739162746858628197066265832496592093483161542234557120456270233281709621509791851907907584000000000000000000000 : Int) = (279067713336859241151093628811736248072201810748646028088993525651498615115889921283705753109413826630296964147802678238532177538594620783389254266207284428612458027903 : Int) * 19693665430788107603527234730224669220393935505752441816898338053055664705475917124249530206074535148384963729826944414377609413048520537127073947320320000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))))) + ((q11EdgeS000G037082P08LogK : Rat) * L2.lo)) = N3.frac (279067713336859241151093628811736248072201810748646028088993525651498615115889921283705753109413826630296964147802678238532177538594620783389254266207284428612458027903) (961604757362700566578478258311751426777047632116818448090739162746858628197066265832496592093483161542234557120456270233281709621509791851907907584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1278809443557669324904365891573030468856749058815093624473918055393224980875059553522696766628216568076945696742009377556987624223929905008251555020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (98468327153940538017636173651123346101969677528762209084491690265278323527379585621247651030372675741924818649134722071888047065242602685635369736601600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-220973162765396740950404207401824092267608090545172562570224545777090627493169087178293040077483150226174253575990779442936313095594069208 : Int) * 1278809443557669324904365891573030468856749058815093624473918055393224980875059553522696766628216568076945696742009377556987624223929905008251555020800000000000 + (2015410598804384952976731635388682476664500646731813737404570568401041201100607684904262909211558472102107878377259128765222185964047759690120530576237 : Int) * 548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375) * (98468327153940538017636173651123346101969677528762209084491690265278323527379585621247651030372675741924818649134722071888047065242602685635369736601600000000000 : Int) = (-39676509185140569220847651234632726588303912240276233161468011336625943948259937333152897741565210799833648769333837140130710199045532092057296359023046477658167 : Int) * 548406552017627858140926345551085380387347653152781236881452278951267449343892899479642021170765845143950128306352086910593975207958984375 * 1278809443557669324904365891573030468856749058815093624473918055393224980875059553522696766628216568076945696742009377556987624223929905008251555020800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))))) = N3.frac (-39676509185140569220847651234632726588303912240276233161468011336625943948259937333152897741565210799833648769333837140130710199045532092057296359023046477658167) (98468327153940538017636173651123346101969677528762209084491690265278323527379585621247651030372675741924818649134722071888047065242602685635369736601600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98468327153940538017636173651123346101969677528762209084491690265278323527379585621247651030372675741924818649134722071888047065242602685635369736601600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734863390659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3646975079775575482134673098189753559332210278843044780907099639454752723236280948935098186310099101552771061079063780440298039453429729097606286540800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39676509185140569220847651234632726588303912240276233161468011336625943948259937333152897741565210799833648769333837140130710199045532092057296359023046477658167 : Int) * 734863390659 + (1 : Int) * 98468327153940538017636173651123346101969677528762209084491690265278323527379585621247651030372675741924818649134722071888047065242602685635369736601600000000000) * (3646975079775575482134673098189753559332210278843044780907099639454752723236280948935098186310099101552771061079063780440298039453429729097606286540800000000000 : Int) = (-1469500340185428659367263415082276010765153976451767905046031465503140670995861276574334259522073901705186667113938256625312877848767511190106271971875795468821 : Int) * 98468327153940538017636173651123346101969677528762209084491690265278323527379585621247651030372675741924818649134722071888047065242602685635369736601600000000000 * 734863390659 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))))) + ((q11EdgeS000G037082P08LogUp - q11EdgeS000G037082P08LogDown) / q11EdgeS000G037082P08LogDown)) = N3.frac (-1469500340185428659367263415082276010765153976451767905046031465503140670995861276574334259522073901705186667113938256625312877848767511190106271971875795468821) (3646975079775575482134673098189753559332210278843044780907099639454752723236280948935098186310099101552771061079063780440298039453429729097606286540800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3646975079775575482134673098189753559332210278843044780907099639454752723236280948935098186310099101552771061079063780440298039453429729097606286540800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35614991013433354317721416974509312102853616004326609188545894916550319562854306141944318225684561538601279893350232230862285541537399698218811392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1469500340185428659367263415082276010765153976451767905046031465503140670995861276574334259522073901705186667113938256625312877848767511190106271971875795468821 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3646975079775575482134673098189753559332210278843044780907099639454752723236280948935098186310099101552771061079063780440298039453429729097606286540800000000000) * (35614991013433354317721416974509312102853616004326609188545894916550319562854306141944318225684561538601279893350232230862285541537399698218811392000000000000000000000 : Int) = (10335841347005792074572221391530555008721411269069761264590344340490174248438819250888383843915313550686223322029616756623548945881890125390165542529597163236418211731 : Int) * 3646975079775575482134673098189753559332210278843044780907099639454752723236280948935098186310099101552771061079063780440298039453429729097606286540800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))))) + ((q11EdgeS000G037082P08LogUp - q11EdgeS000G037082P08LogDown) / q11EdgeS000G037082P08LogDown)) + ((q11EdgeS000G037082P08LogK : Rat) * L2.hi)) = N3.frac (10335841347005792074572221391530555008721411269069761264590344340490174248438819250888383843915313550686223322029616756623548945881890125390165542529597163236418211731) (35614991013433354317721416974509312102853616004326609188545894916550319562854306141944318225684561538601279893350232230862285541537399698218811392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (961604757362700566578478258311751426777047632116818448090739162746858628197066265832496592093483161542234557120456270233281709621509791851907907584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319089723091 : Int) * 961604757362700566578478258311751426777047632116818448090739162746858628197066265832496592093483161542234557120456270233281709621509791851907907584000000000000000000000 ≤ (279067713336859241151093628811736248072201810748646028088993525651498615115889921283705753109413826630296964147802678238532177538594620783389254266207284428612458027903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 883881615951643012514122849137263385945650766971972896200150598355846890411087946436847945296026675484221803388360235091366661571416949452544909788301795332106357833728 rfl
  have hInt115 : (279067713336859241151093628811736248072201810748646028088993525651498615115889921283705753109413826630296964147802678238532177538594620783389254266207284428612458027903 : Int) * 1099511627776 < ((319089723091 : Int)+1) * 961604757362700566578478258311751426777047632116818448090739162746858628197066265832496592093483161542234557120456270233281709621509791851907907584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77723141411057554064355409174488040831396865144845551890588564391011737785978319395648646797456486058012753732096035141915048050092842399362997795698204667893642166271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))))) + ((q11EdgeS000G037082P08LogK : Rat) * L2.lo))) = N3.frac (319089723091) 1099511627776 := root129_rdn_cert (319089723091 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35614991013433354317721416974509312102853616004326609188545894916550319562854306141944318225684561538601279893350232230862285541537399698218811392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319089726560 : Int)-1) * 35614991013433354317721416974509312102853616004326609188545894916550319562854306141944318225684561538601279893350232230862285541537399698218811392000000000000000000000 < (10335841347005792074572221391530555008721411269069761264590344340490174248438819250888383843915313550686223322029616756623548945881890125390165542529597163236418211731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131582601214170739810885581239166533879242428675251880711080759594620903045111075859523268348962126087875191608676905657837430792016345549373479626172304242828640255 rfl
  have hInt119 : (10335841347005792074572221391530555008721411269069761264590344340490174248438819250888383843915313550686223322029616756623548945881890125390165542529597163236418211731 : Int) * 1099511627776 ≤ (319089726560 : Int) * 35614991013433354317721416974509312102853616004326609188545894916550319562854306141944318225684561538601279893350232230862285541537399698218811392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32483408412219183577910531393270145568974373575651357307834814156955698659809195066084794957335599412513404701741555325204448110745383352669437912373827695757171359744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))))) + ((q11EdgeS000G037082P08LogUp - q11EdgeS000G037082P08LogDown) / q11EdgeS000G037082P08LogDown)) + ((q11EdgeS000G037082P08LogK : Rat) * L2.hi))) = N3.frac (319089726560) 1099511627776 := root129_rup_cert (319089726560 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082P08LogPositive.lo = N3.frac (319089723091) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G037082P08LogPositive.hi = N3.frac (9971553955) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319089723091 : Int) * 1099511627776 = (319089723091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))))) + ((q11EdgeS000G037082P08LogK : Rat) * L2.lo))) = q11EdgeS000G037082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319089726560 : Int) * 34359738368 = (9971553955 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082P08LogY * q11EdgeS000G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P08LogY) * q11EdgeS000G037082P08LogP6) / ((1 : Rat) - (q11EdgeS000G037082P08LogY ^ 2))))) + ((q11EdgeS000G037082P08LogUp - q11EdgeS000G037082P08LogDown) / q11EdgeS000G037082P08LogDown)) + ((q11EdgeS000G037082P08LogK : Rat) * L2.hi))) = q11EdgeS000G037082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082P08LogValue : QI := ⟨((319089723091 : Rat) / 1099511627776), ((9971553955 : Rat) / 34359738368)⟩
theorem q11EdgeS000G037082P08LogValue_exact : logI q11EdgeS000G037082P08LogArgument = q11EdgeS000G037082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082P08LogArgument q11EdgeS000G037082P08LogK q11EdgeS000G037082P08LogPositive q11EdgeS000G037082P08LogValue q11EdgeS000G037082P08LogK_exact q11EdgeS000G037082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P08LogArgument = N3.frac (2092066359296203469439380440312225532748161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (2092066359296203469439380440312225532748161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2092066359296203469439380440312225532748160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P08LogPositive.lo = N3.frac (319089723091) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082P08LogPositive.hi = N3.frac (9971553955) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G037082P08LogValue.lo = N3.frac (319089723091) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082P08LogValue.hi = N3.frac (9971553955) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319089723091 : Int) * 1099511627776 = (319089723091 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082P08LogPositive.lo = q11EdgeS000G037082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9971553955 : Int) * 34359738368 = (9971553955 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G037082P08LogPositive.hi = q11EdgeS000G037082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082P08AtanMagnitude : Rat := ((1444051288044270925631 : Rat) / 82354336825000000000)
def q11EdgeS000G037082P08AtanReduced : Rat := ((82354336825000000000 : Rat) / 1444051288044270925631)
def q11EdgeS000G037082P08AtanRatio : Rat := ((82354336825000000000 : Rat) / 1444051288044270925631)
def q11EdgeS000G037082P08AtanDown : Rat := ((1959538065 : Rat) / 34359738368)
def q11EdgeS000G037082P08AtanUp : Rat := ((62705218081 : Rat) / 1099511627776)
def q11EdgeS000G037082P08AtanIndex : Nat := 0
theorem q11EdgeS000G037082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082P08AtanArgument = q11EdgeS000G037082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082P08AtanArgument = N3.frac (1444051288044270925631) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (1444051288044270925631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444051288044270925631 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082P08AtanMagnitude = N3.frac (1444051288044270925631) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1444051288044270925631 : Int) * 82354336825000000000 = (1444051288044270925631 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082P08AtanArgument = q11EdgeS000G037082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082P08AtanMagnitude = q11EdgeS000G037082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G037082P08AtanMagnitude = N3.frac (1444051288044270925631) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (1444051288044270925631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361696951219270925630 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (1444051288044270925631 : Int) = (82354336825000000000 : Int) * 1 * (1444051288044270925631 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082P08AtanMagnitude) = N3.frac (82354336825000000000) (1444051288044270925631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082P08AtanReduced = N3.frac (82354336825000000000) (1444051288044270925631) := rfl
  have hInt14 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 1444051288044270925631 = (82354336825000000000 : Int) * 1444051288044270925631 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082P08AtanMagnitude) = q11EdgeS000G037082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082P08AtanIndex_exact : atIdx q11EdgeS000G037082P08AtanReduced = q11EdgeS000G037082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G037082P08AtanReduced = N3.frac (82354336825000000000) (1444051288044270925631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1444051288044270925631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1444051288044270925630 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 1444051288044270925631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785216593444270925630 rfl
  have hBridge13 : q11EdgeS000G037082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082P08AtanIndex]
theorem q11EdgeS000G037082P08AtanRatio_exact : (q11EdgeS000G037082P08AtanReduced - (q11EdgeS000G037082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082P08AtanReduced * ((q11EdgeS000G037082P08AtanIndex : Rat) / 4)) = q11EdgeS000G037082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G037082P08AtanReduced = N3.frac (82354336825000000000) (1444051288044270925631) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 1444051288044270925631) * (1444051288044270925631 : Int) = (82354336825000000000 : Int) * 1444051288044270925631 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082P08AtanReduced - ((q11EdgeS000G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (1444051288044270925631) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1444051288044270925631 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082P08AtanReduced * ((q11EdgeS000G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082P08AtanReduced * ((q11EdgeS000G037082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (1444051288044270925631 : Int) = (82354336825000000000 : Int) * 1444051288044270925631 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P08AtanReduced - ((q11EdgeS000G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P08AtanReduced * ((q11EdgeS000G037082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (1444051288044270925631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082P08AtanRatio = N3.frac (82354336825000000000) (1444051288044270925631) := rfl
  have hInt35 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1444051288044270925631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 1444051288044270925631 = (82354336825000000000 : Int) * 1444051288044270925631 := rfl
  have hBridge38 : ((q11EdgeS000G037082P08AtanReduced - ((q11EdgeS000G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P08AtanReduced * ((q11EdgeS000G037082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082P08AtanDown_exact : rdn q11EdgeS000G037082P08AtanRatio = q11EdgeS000G037082P08AtanDown := by
  have hBridge1 : q11EdgeS000G037082P08AtanRatio = N3.frac (82354336825000000000) (1444051288044270925631) := rfl
  have hInt2 : 0 < (1444051288044270925631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62705218080 : Int) * 1444051288044270925631 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1347824564904683391520 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((62705218080 : Int)+1) * 1444051288044270925631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96226723139587534110 rfl
  have hBridge5 : (rdn q11EdgeS000G037082P08AtanRatio) = N3.frac (62705218080) 1099511627776 := root129_rdn_cert (62705218080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62705218080 : Int) * 34359738368 = (1959538065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082P08AtanRatio) = q11EdgeS000G037082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082P08AtanUp_exact : rup q11EdgeS000G037082P08AtanRatio = q11EdgeS000G037082P08AtanUp := by
  have hBridge1 : q11EdgeS000G037082P08AtanRatio = N3.frac (82354336825000000000) (1444051288044270925631) := rfl
  have hInt2 : 0 < (1444051288044270925631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62705218081 : Int)-1) * 1444051288044270925631 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1347824564904683391519 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (62705218081 : Int) * 1444051288044270925631 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96226723139587534111 rfl
  have hBridge5 : (rup q11EdgeS000G037082P08AtanRatio) = N3.frac (62705218081) 1099511627776 := root129_rup_cert (62705218081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P08AtanUp = N3.frac (62705218081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62705218081 : Int) * 1099511627776 = (62705218081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082P08AtanRatio) = q11EdgeS000G037082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082P08AtanH0 : Rat := ((176408307242796631693136037813997746459190450248574770788334688179193581237621260703709785133861737988325273 : Rat) / (77 * 2 ^ 350))
def q11EdgeS000G037082P08AtanH1 : Rat := ((149294271479816753020972919094245882195387666291776491533263815786029449232835535630997 : Rat) / (231 * 2 ^ 280))
def q11EdgeS000G037082P08AtanH2 : Rat := ((126410239854448766604080785225443315183206509374662949397813174973 : Rat) / (385 * 2 ^ 210))
def q11EdgeS000G037082P08AtanH3 : Rat := ((15293081288729110586230586604138975500256711 : Rat) / (77 * 2 ^ 140))
def q11EdgeS000G037082P08AtanH4 : Rat := ((12951949723037868839639 : Rat) / (99 * 2 ^ 70))
def q11EdgeS000G037082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P08AtanP1 : Rat := ((3839789428183944225 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G037082P08AtanP2 : Rat := ((14743982852793181365027142077910850625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G037082P08AtanP3 : Rat := ((56613789487480608575188159915290396309848393537306390625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G037082P08AtanP4 : Rat := ((217385030363459358793601407300396779605280231386490524935428145111062890625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G037082P08AtanP5 : Rat := ((834712741435056964340137517870271520358381873272229177739436049330199678460637314842275390625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G037082P08AtanP6 : Rat := ((3205121160132769868571929978320828891479672233529435638610127891021855022513259824623367656271188656465087890625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G037082P08AtanH6_exact : hsum (-q11EdgeS000G037082P08AtanDown ^ 2) 6 0 = q11EdgeS000G037082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge8 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (-3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082P08AtanH5_exact : hsum (-q11EdgeS000G037082P08AtanDown ^ 2) 5 1 = q11EdgeS000G037082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge8 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (-3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3839789428183944225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH6)) = q11EdgeS000G037082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P08AtanDown ^ 2) 5 0 q11EdgeS000G037082P08AtanH6 q11EdgeS000G037082P08AtanH5 q11EdgeS000G037082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_159463079392e70f : q11EdgeS000G037082P08AtanH4 = N3.frac (12951949723037868839639) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanH4_exact : hsum (-q11EdgeS000G037082P08AtanDown ^ 2) 4 2 = q11EdgeS000G037082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge8 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (-3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P08AtanH4 = N3.frac (12951949723037868839639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_159463079392e70f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3839789428183944225 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-3839789428183944225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH5) = N3.frac (-3839789428183944225) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-3839789428183944225 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12951949723037868839639 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH5)) = N3.frac (12951949723037868839639) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12951949723037868839639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12951949723037868839639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH5)) = q11EdgeS000G037082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P08AtanDown ^ 2) 4 1 q11EdgeS000G037082P08AtanH5 q11EdgeS000G037082P08AtanH4 q11EdgeS000G037082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f5985f8693c1f7f : q11EdgeS000G037082P08AtanH3 = N3.frac (15293081288729110586230586604138975500256711) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanH3_exact : hsum (-q11EdgeS000G037082P08AtanDown ^ 2) 3 3 = q11EdgeS000G037082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge8 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (-3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P08AtanH3 = N3.frac (15293081288729110586230586604138975500256711) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4f5985f8693c1f7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P08AtanH4 = N3.frac (12951949723037868839639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_159463079392e70f
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3839789428183944225 : Int) * (12951949723037868839639 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-5525862180098974796459958329539005014975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH4) = N3.frac (-5525862180098974796459958329539005014975) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-5525862180098974796459958329539005014975 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15293081288729110586230586604138975500256711 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH4)) = N3.frac (15293081288729110586230586604138975500256711) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15293081288729110586230586604138975500256711 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15293081288729110586230586604138975500256711 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH4)) = q11EdgeS000G037082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P08AtanDown ^ 2) 3 2 q11EdgeS000G037082P08AtanH4 q11EdgeS000G037082P08AtanH3 q11EdgeS000G037082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_418f0933ac4ff10b : q11EdgeS000G037082P08AtanH2 = N3.frac (126410239854448766604080785225443315183206509374662949397813174973) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanH2_exact : hsum (-q11EdgeS000G037082P08AtanDown ^ 2) 2 4 = q11EdgeS000G037082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge8 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (-3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P08AtanH2 = N3.frac (126410239854448766604080785225443315183206509374662949397813174973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_418f0933ac4ff10b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P08AtanH3 = N3.frac (15293081288729110586230586604138975500256711) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4f5985f8693c1f7f
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3839789428183944225 : Int) * (15293081288729110586230586604138975500256711 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-58722211856819728370368366294534740092830455824540016005943975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH3) = N3.frac (-58722211856819728370368366294534740092830455824540016005943975) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-58722211856819728370368366294534740092830455824540016005943975 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126410239854448766604080785225443315183206509374662949397813174973 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH3)) = N3.frac (126410239854448766604080785225443315183206509374662949397813174973) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126410239854448766604080785225443315183206509374662949397813174973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126410239854448766604080785225443315183206509374662949397813174973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH3)) = q11EdgeS000G037082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P08AtanDown ^ 2) 2 3 q11EdgeS000G037082P08AtanH3 q11EdgeS000G037082P08AtanH2 q11EdgeS000G037082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ff96488860b0788 : q11EdgeS000G037082P08AtanH1 = N3.frac (149294271479816753020972919094245882195387666291776491533263815786029449232835535630997) (((231 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanH1_exact : hsum (-q11EdgeS000G037082P08AtanDown ^ 2) 1 5 = q11EdgeS000G037082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge8 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (-3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P08AtanH1 = N3.frac (149294271479816753020972919094245882195387666291776491533263815786029449232835535630997) (((231 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0ff96488860b0788
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P08AtanH2 = N3.frac (126410239854448766604080785225443315183206509374662949397813174973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_418f0933ac4ff10b
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3839789428183944225 : Int) * (126410239854448766604080785225443315183206509374662949397813174973 : Int) * (((77 * 2 ^ 280 : Nat) : Int) : Int) = (-97077740521461813275215910388357872025886771746083867708579921288726909321839576185 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH2) = N3.frac (-97077740521461813275215910388357872025886771746083867708579921288726909321839576185) (((77 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 280 : Nat) : Int) + (-97077740521461813275215910388357872025886771746083867708579921288726909321839576185 : Int) * 3) * (((231 * 2 ^ 280 : Nat) : Int) : Int) = (149294271479816753020972919094245882195387666291776491533263815786029449232835535630997 : Int) * 3 * ((77 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH2)) = N3.frac (149294271479816753020972919094245882195387666291776491533263815786029449232835535630997) (((231 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (149294271479816753020972919094245882195387666291776491533263815786029449232835535630997 : Int) * ((231 * 2 ^ 280 : Nat) : Int) = (149294271479816753020972919094245882195387666291776491533263815786029449232835535630997 : Int) * ((231 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH2)) = q11EdgeS000G037082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P08AtanDown ^ 2) 1 4 q11EdgeS000G037082P08AtanH2 q11EdgeS000G037082P08AtanH1 q11EdgeS000G037082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4a5604e9842a363 : q11EdgeS000G037082P08AtanH0 = N3.frac (176408307242796631693136037813997746459190450248574770788334688179193581237621260703709785133861737988325273) (((77 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanH0_exact : hsum (-q11EdgeS000G037082P08AtanDown ^ 2) 0 6 = q11EdgeS000G037082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge8 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (-3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P08AtanH0 = N3.frac (176408307242796631693136037813997746459190450248574770788334688179193581237621260703709785133861737988325273) (((77 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d4a5604e9842a363
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P08AtanH1 = N3.frac (149294271479816753020972919094245882195387666291776491533263815786029449232835535630997) (((231 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0ff96488860b0788
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3839789428183944225 : Int) * (149294271479816753020972919094245882195387666291776491533263815786029449232835535630997 : Int) * (((77 * 2 ^ 350 : Nat) : Int) : Int) = (-191086188438874700897171124262947982145053917382875739459652453599480221192069517681643455617939876380775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((231 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH1) = N3.frac (-191086188438874700897171124262947982145053917382875739459652453599480221192069517681643455617939876380775) (((77 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 350 : Nat) : Int) + (-191086188438874700897171124262947982145053917382875739459652453599480221192069517681643455617939876380775 : Int) * 1) * (((77 * 2 ^ 350 : Nat) : Int) : Int) = (176408307242796631693136037813997746459190450248574770788334688179193581237621260703709785133861737988325273 : Int) * 1 * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH1)) = N3.frac (176408307242796631693136037813997746459190450248574770788334688179193581237621260703709785133861737988325273) (((77 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (176408307242796631693136037813997746459190450248574770788334688179193581237621260703709785133861737988325273 : Int) * ((77 * 2 ^ 350 : Nat) : Int) = (176408307242796631693136037813997746459190450248574770788334688179193581237621260703709785133861737988325273 : Int) * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P08AtanDown ^ 2)) * q11EdgeS000G037082P08AtanH1)) = q11EdgeS000G037082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P08AtanDown ^ 2) 0 5 q11EdgeS000G037082P08AtanH1 q11EdgeS000G037082P08AtanH0 q11EdgeS000G037082P08AtanH1_exact hBridge33
theorem q11EdgeS000G037082P08AtanP0_exact : (q11EdgeS000G037082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e4ee2bf58ec71965 : q11EdgeS000G037082P08AtanP1 = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanP1_exact : (q11EdgeS000G037082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G037082P08AtanP1 = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e4ee2bf58ec71965
  have hBridge2 : q11EdgeS000G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge10 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3839789428183944225 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P08AtanP0 * (q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3839789428183944225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (3839789428183944225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P08AtanP0 * (q11EdgeS000G037082P08AtanDown ^ 2)) = q11EdgeS000G037082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08AtanDown ^ 2) 0 q11EdgeS000G037082P08AtanP0 q11EdgeS000G037082P08AtanP1 q11EdgeS000G037082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49250c5566ea4923 : q11EdgeS000G037082P08AtanP2 = N3.frac (14743982852793181365027142077910850625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanP2_exact : (q11EdgeS000G037082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G037082P08AtanP2 = N3.frac (14743982852793181365027142077910850625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_49250c5566ea4923
  have hBridge2 : q11EdgeS000G037082P08AtanP1 = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e4ee2bf58ec71965
  have hBridge3 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge10 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3839789428183944225 : Int) * (3839789428183944225 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (14743982852793181365027142077910850625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P08AtanP1 * (q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (14743982852793181365027142077910850625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14743982852793181365027142077910850625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (14743982852793181365027142077910850625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P08AtanP1 * (q11EdgeS000G037082P08AtanDown ^ 2)) = q11EdgeS000G037082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08AtanDown ^ 2) 1 q11EdgeS000G037082P08AtanP1 q11EdgeS000G037082P08AtanP2 q11EdgeS000G037082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_023b0f311fbdbf73 : q11EdgeS000G037082P08AtanP3 = N3.frac (56613789487480608575188159915290396309848393537306390625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanP3_exact : (q11EdgeS000G037082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G037082P08AtanP3 = N3.frac (56613789487480608575188159915290396309848393537306390625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_023b0f311fbdbf73
  have hBridge2 : q11EdgeS000G037082P08AtanP2 = N3.frac (14743982852793181365027142077910850625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_49250c5566ea4923
  have hBridge3 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge10 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14743982852793181365027142077910850625 : Int) * (3839789428183944225 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (56613789487480608575188159915290396309848393537306390625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P08AtanP2 * (q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (56613789487480608575188159915290396309848393537306390625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56613789487480608575188159915290396309848393537306390625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (56613789487480608575188159915290396309848393537306390625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P08AtanP2 * (q11EdgeS000G037082P08AtanDown ^ 2)) = q11EdgeS000G037082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08AtanDown ^ 2) 2 q11EdgeS000G037082P08AtanP2 q11EdgeS000G037082P08AtanP3 q11EdgeS000G037082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_693d77502ca86fbc : q11EdgeS000G037082P08AtanP4 = N3.frac (217385030363459358793601407300396779605280231386490524935428145111062890625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanP4_exact : (q11EdgeS000G037082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G037082P08AtanP4 = N3.frac (217385030363459358793601407300396779605280231386490524935428145111062890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_693d77502ca86fbc
  have hBridge2 : q11EdgeS000G037082P08AtanP3 = N3.frac (56613789487480608575188159915290396309848393537306390625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_023b0f311fbdbf73
  have hBridge3 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge10 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56613789487480608575188159915290396309848393537306390625 : Int) * (3839789428183944225 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (217385030363459358793601407300396779605280231386490524935428145111062890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P08AtanP3 * (q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (217385030363459358793601407300396779605280231386490524935428145111062890625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217385030363459358793601407300396779605280231386490524935428145111062890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (217385030363459358793601407300396779605280231386490524935428145111062890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P08AtanP3 * (q11EdgeS000G037082P08AtanDown ^ 2)) = q11EdgeS000G037082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08AtanDown ^ 2) 3 q11EdgeS000G037082P08AtanP3 q11EdgeS000G037082P08AtanP4 q11EdgeS000G037082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eeeae9b1ba2b961a : q11EdgeS000G037082P08AtanP5 = N3.frac (834712741435056964340137517870271520358381873272229177739436049330199678460637314842275390625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanP5_exact : (q11EdgeS000G037082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G037082P08AtanP5 = N3.frac (834712741435056964340137517870271520358381873272229177739436049330199678460637314842275390625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_eeeae9b1ba2b961a
  have hBridge2 : q11EdgeS000G037082P08AtanP4 = N3.frac (217385030363459358793601407300396779605280231386490524935428145111062890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_693d77502ca86fbc
  have hBridge3 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge10 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217385030363459358793601407300396779605280231386490524935428145111062890625 : Int) * (3839789428183944225 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (834712741435056964340137517870271520358381873272229177739436049330199678460637314842275390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P08AtanP4 * (q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (834712741435056964340137517870271520358381873272229177739436049330199678460637314842275390625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834712741435056964340137517870271520358381873272229177739436049330199678460637314842275390625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (834712741435056964340137517870271520358381873272229177739436049330199678460637314842275390625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P08AtanP4 * (q11EdgeS000G037082P08AtanDown ^ 2)) = q11EdgeS000G037082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08AtanDown ^ 2) 4 q11EdgeS000G037082P08AtanP4 q11EdgeS000G037082P08AtanP5 q11EdgeS000G037082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_50bef2fc64aceac1 : q11EdgeS000G037082P08AtanP6 = N3.frac (3205121160132769868571929978320828891479672233529435638610127891021855022513259824623367656271188656465087890625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanP6_exact : (q11EdgeS000G037082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G037082P08AtanP6 = N3.frac (3205121160132769868571929978320828891479672233529435638610127891021855022513259824623367656271188656465087890625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_50bef2fc64aceac1
  have hBridge2 : q11EdgeS000G037082P08AtanP5 = N3.frac (834712741435056964340137517870271520358381873272229177739436049330199678460637314842275390625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_eeeae9b1ba2b961a
  have hBridge3 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1959538065 : Int) * (1959538065 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (3839789428183944225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P08AtanDown ^ 2) = (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanDown) := pow_two q11EdgeS000G037082P08AtanDown
  have hBridge10 : (q11EdgeS000G037082P08AtanDown ^ 2) = N3.frac (3839789428183944225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (834712741435056964340137517870271520358381873272229177739436049330199678460637314842275390625 : Int) * (3839789428183944225 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (3205121160132769868571929978320828891479672233529435638610127891021855022513259824623367656271188656465087890625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P08AtanP5 * (q11EdgeS000G037082P08AtanDown ^ 2)) = N3.frac (3205121160132769868571929978320828891479672233529435638610127891021855022513259824623367656271188656465087890625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3205121160132769868571929978320828891479672233529435638610127891021855022513259824623367656271188656465087890625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (3205121160132769868571929978320828891479672233529435638610127891021855022513259824623367656271188656465087890625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P08AtanP5 * (q11EdgeS000G037082P08AtanDown ^ 2)) = q11EdgeS000G037082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P08AtanDown ^ 2) 5 q11EdgeS000G037082P08AtanP5 q11EdgeS000G037082P08AtanP6 q11EdgeS000G037082P08AtanP5_exact hBridge19
def q11EdgeS000G037082P08AtanSeries : QI := ⟨((5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Rat) / (1001 * 2 ^ 455)), ((5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Rat) / (1001 * 2 ^ 455))⟩
def q11EdgeS000G037082P08AtanShifted : QI := ⟨((5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Rat) / (1001 * 2 ^ 455)), ((5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Rat) / (1001 * 2 ^ 455))⟩
def q11EdgeS000G037082P08AtanPositive : QI := ⟨((13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539 : Rat) / (95462799072265625 * 2 ^ 455)), ((13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973 : Rat) / (95462799072265625 * 2 ^ 455))⟩
def q11EdgeS000G037082P08AtanValue : QI := ⟨((416117864287 : Rat) / 274877906944), ((832235728575 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a8c510b406418361 : q11EdgeS000G037082P08AtanSeries.lo = N3.frac (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e24d02b3da6b4d84 : q11EdgeS000G037082P08AtanSeries.hi = N3.frac (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanSeries_exact : atser q11EdgeS000G037082P08AtanRatio = q11EdgeS000G037082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082P08AtanRatio q11EdgeS000G037082P08AtanDown q11EdgeS000G037082P08AtanUp q11EdgeS000G037082P08AtanH0 q11EdgeS000G037082P08AtanP6 q11EdgeS000G037082P08AtanSeries
    q11EdgeS000G037082P08AtanDown_exact q11EdgeS000G037082P08AtanUp_exact q11EdgeS000G037082P08AtanH0_exact q11EdgeS000G037082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P08AtanDown = N3.frac (1959538065) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G037082P08AtanUp = N3.frac (62705218081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082P08AtanH0 = N3.frac (176408307242796631693136037813997746459190450248574770788334688179193581237621260703709785133861737988325273) (((77 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d4a5604e9842a363
  have hBridge7 : q11EdgeS000G037082P08AtanP6 = N3.frac (3205121160132769868571929978320828891479672233529435638610127891021855022513259824623367656271188656465087890625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_50bef2fc64aceac1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1959538065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1959538065 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (1959538065 : Int) * (176408307242796631693136037813997746459190450248574770788334688179193581237621260703709785133861737988325273 : Int) * (((77 * 2 ^ 385 : Nat) : Int) : Int) = (345678793024475196856485465319807974011002656346570975358391879447035363438788670402208010682773196035179898045016745 : Int) * 34359738368 * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanH0) = N3.frac (345678793024475196856485465319807974011002656346570975358391879447035363438788670402208010682773196035179898045016745) (((77 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1959538065 : Int) * (3205121160132769868571929978320828891479672233529435638610127891021855022513259824623367656271188656465087890625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (6280556916217123011351743983034288995206171915324498431824129296975496663526164593584713210953230135139548065250244140625 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanP6) = N3.frac (6280556916217123011351743983034288995206171915324498431824129296975496663526164593584713210953230135139548065250244140625) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6280556916217123011351743983034288995206171915324498431824129296975496663526164593584713210953230135139548065250244140625 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (6280556916217123011351743983034288995206171915324498431824129296975496663526164593584713210953230135139548065250244140625 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanP6) / (13 : Rat)) = N3.frac (6280556916217123011351743983034288995206171915324498431824129296975496663526164593584713210953230135139548065250244140625) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((345678793024475196856485465319807974011002656346570975358391879447035363438788670402208010682773196035179898045016745 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (6280556916217123011351743983034288995206171915324498431824129296975496663526164593584713210953230135139548065250244140625 : Int) * ((77 * 2 ^ 385 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Int) * ((77 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanH0) - ((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanP6) / (13 : Rat))) = N3.frac (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((345678793024475196856485465319807974011002656346570975358391879447035363438788670402208010682773196035179898045016745 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (6280556916217123011351743983034288995206171915324498431824129296975496663526164593584713210953230135139548065250244140625 : Int) * ((77 * 2 ^ 385 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (5305371324557249178695314939262041684585994143414859980126066605114523390430074915018655734679172113349206861873328215524386326227424681565 : Int) * ((77 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanH0) + ((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanP6) / (13 : Rat))) = N3.frac (5305371324557249178695314939262041684585994143414859980126066605114523390430074915018655734679172113349206861873328215524386326227424681565) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62705218081 : Int) * 34359738368 - (1959538065 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G037082P08AtanUp - q11EdgeS000G037082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((5305371324557249178695314939262041684585994143414859980126066605114523390430074915018655734679172113349206861873328215524386326227424681565 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 455 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanH0) + ((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P08AtanUp - q11EdgeS000G037082P08AtanDown)) = N3.frac (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082P08AtanSeries.lo = N3.frac (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a8c510b406418361
  have hBridge52 : q11EdgeS000G037082P08AtanSeries.hi = N3.frac (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e24d02b3da6b4d84
  have hInt53 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanH0) - ((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanP6) / (13 : Rat))) = q11EdgeS000G037082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanH0) + ((q11EdgeS000G037082P08AtanDown * q11EdgeS000G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P08AtanUp - q11EdgeS000G037082P08AtanDown)) = q11EdgeS000G037082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a224602cf25de3b6 : q11EdgeS000G037082P08AtanShifted.lo = N3.frac (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02b912a13aca1c64 : q11EdgeS000G037082P08AtanShifted.hi = N3.frac (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanShifted_exact : atanS q11EdgeS000G037082P08AtanReduced = q11EdgeS000G037082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082P08AtanReduced q11EdgeS000G037082P08AtanRatio q11EdgeS000G037082P08AtanIndex q11EdgeS000G037082P08AtanSeries q11EdgeS000G037082P08AtanShifted
    q11EdgeS000G037082P08AtanIndex_exact q11EdgeS000G037082P08AtanRatio_exact q11EdgeS000G037082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P08AtanSeries.lo = N3.frac (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a8c510b406418361
  have hBridge5 : q11EdgeS000G037082P08AtanSeries.hi = N3.frac (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e24d02b3da6b4d84
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) + (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Int) * 1) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Int) * 1 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082P08AtanSeries.lo) = N3.frac (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) + (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Int) * 1) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Int) * 1 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082P08AtanSeries.hi) = N3.frac (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082P08AtanShifted.lo = N3.frac (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a224602cf25de3b6
  have hBridge17 : q11EdgeS000G037082P08AtanShifted.hi = N3.frac (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_02b912a13aca1c64
  have hInt18 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082P08AtanSeries.lo) = q11EdgeS000G037082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082P08AtanSeries.hi) = q11EdgeS000G037082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c41f1d260d2dbe85 : q11EdgeS000G037082P08AtanPositive.lo = N3.frac (13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5035d9b685b0bea3 : q11EdgeS000G037082P08AtanPositive.hi = N3.frac (13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P08AtanPositive_exact : atanP q11EdgeS000G037082P08AtanMagnitude = q11EdgeS000G037082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082P08AtanMagnitude q11EdgeS000G037082P08AtanReduced q11EdgeS000G037082P08AtanShifted q11EdgeS000G037082P08AtanPositive
    q11EdgeS000G037082P08AtanReduced_exact q11EdgeS000G037082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P08AtanMagnitude = N3.frac (1444051288044270925631) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (1444051288044270925631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361696951219270925630 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082P08AtanShifted.lo = N3.frac (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a224602cf25de3b6
  have hBridge24 : q11EdgeS000G037082P08AtanShifted.hi = N3.frac (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_02b912a13aca1c64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) - (5305371324641948957864471911748552689173617031205993815344914029179026871270993980238181834797061956504426701890280382338728519080232394333 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539 : Int) * 100000000000000000000 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P08AtanShifted.hi) = N3.frac (13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) - (5305371324557248211489549841825097936417420756134354718375591645141764889514163180792169551649824701303372375075887404033984277689827025315 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973 : Int) * 200000000000000000000 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P08AtanShifted.lo) = N3.frac (13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082P08AtanPositive.lo = N3.frac (13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c41f1d260d2dbe85
  have hBridge46 : q11EdgeS000G037082P08AtanPositive.hi = N3.frac (13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5035d9b685b0bea3
  have hInt47 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P08AtanShifted.hi) = q11EdgeS000G037082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P08AtanShifted.lo) = q11EdgeS000G037082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082P08AtanValue_exact : atanI q11EdgeS000G037082P08AtanArgument = q11EdgeS000G037082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082P08AtanArgument q11EdgeS000G037082P08AtanMagnitude q11EdgeS000G037082P08AtanPositive q11EdgeS000G037082P08AtanValue
    q11EdgeS000G037082P08AtanMagnitude_exact q11EdgeS000G037082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P08AtanArgument = N3.frac (1444051288044270925631) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (1444051288044270925631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444051288044270925631 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P08AtanPositive.lo = N3.frac (13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c41f1d260d2dbe85
  have hBridge10 : q11EdgeS000G037082P08AtanPositive.hi = N3.frac (13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5035d9b685b0bea3
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1664471457148 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) ≤ (13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 562422869965886842153574296970289577616807461062016220909374164936760526158412817013035647624055352967771199404319616124450392465097134626028367867019264 rfl
  have hInt13 : (13444935307865704198439366928499456348597208585284680517653920929741266997663825994545678773275810719176124997781893579994991346900664633950577393565823539 : Int) * 1099511627776 < ((1664471457148 : Int)+1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8318992694241907316048002017676836141230787778781799432676706027687994447004567178708610370008724543593792327547248305158119629876739665373971632132980735 rfl
  have hBridge14 : (rdn q11EdgeS000G037082P08AtanPositive.lo) = N3.frac (1664471457148) 1099511627776 := root129_rdn_cert (1664471457148 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1664471457150 : Int)-1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) < (13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 562524337667219542943713058884084563954857746437787208868210356983568610626190255109031493155512279006529945761969555431200853689213129234896705235714047 rfl
  have hInt17 : (13444935307873781891123594302600732016848028275927705946603051864012887311679745172616614693674923849821948034122955979758631859675346081289572335962688973 : Int) * 1099511627776 ≤ (1664471457150 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8318891226540574615257863255763041154892737493406028444717869835641186362536789740612614524477267617555033581189598365851369168652623670765103294764285952 rfl
  have hBridge18 : (rup q11EdgeS000G037082P08AtanPositive.hi) = N3.frac (1664471457150) 1099511627776 := root129_rup_cert (1664471457150 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082P08AtanValue.lo = N3.frac (416117864287) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G037082P08AtanValue.hi = N3.frac (832235728575) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664471457148 : Int) * 274877906944 = (416117864287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082P08AtanPositive.lo) = q11EdgeS000G037082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664471457150 : Int) * 549755813888 = (832235728575 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082P08AtanPositive.hi) = q11EdgeS000G037082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082P08 : EV := ⟨⟨((-975419649601 : Rat) / 1099511627776), ((-487709823799 : Rat) / 549755813888)⟩, ⟨((319089723091 : Rat) / 2199023255552), ((9971553955 : Rat) / 68719476736)⟩, ⟨((416117864287 : Rat) / 274877906944), ((832235728575 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G037082P08AtU_exact : edge q11EdgeS000G037082P08U q11EdgeS000G037082Y = q11EdgeS000G037082P08 := by
  refine q11Edge082_exact q11EdgeS000G037082P08U q11EdgeS000G037082Y q11EdgeS000G037082P08LogArgument q11EdgeS000G037082P08AtanArgument q11EdgeS000G037082P08LogValue q11EdgeS000G037082P08AtanValue q11EdgeS000G037082P08
    q11EdgeS000G037082P08LogArgument_exact q11EdgeS000G037082P08AtanArgument_exact q11EdgeS000G037082P08LogValue_exact q11EdgeS000G037082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P08U = N3.frac (1444051288044270925631) (1251034646447456845000) := rfl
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
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (1444051288044270925631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444051288044270925631 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082P08LogValue.lo = N3.frac (319089723091) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082P08LogValue.hi = N3.frac (9971553955) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319089723091 : Int) * (2199023255552 : Int) = (319089723091 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.lo) = N3.frac (319089723091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (9971553955 : Int) * (68719476736 : Int) = (9971553955 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.hi) = N3.frac (9971553955) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082P08AtanValue.lo = N3.frac (416117864287) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G037082P08AtanValue.hi = N3.frac (832235728575) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319089723091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879933532461 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879933532461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1444051288044270925631 : Int) * (-1879933532461 : Int) * (2751054281039231862602926653440000 : Int) = (-2714720438987923257374804055407891 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2714720438987923257374804055407891) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074630578530949946329268224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (416117864287 : Int) * (1074630578530949946329268224 : Int) = (107090971107472613964921875 : Int) * 250206929289491369 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082P08AtanValue.lo) = N3.frac (107090971107472613964921875) (1074630578530949946329268224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074630578530949946329268224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2714720438987923257374804055407891 : Int) * 1074630578530949946329268224 + (107090971107472613964921875 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (-2440567552952793365624604055407891 : Int) * 2751054281039231862602926653440000 * 1074630578530949946329268224 := rfl
  have hBridge57 : ((q11EdgeS000G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P08AtanValue.lo)) = N3.frac (-2440567552952793365624604055407891) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((9971553955 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-58747922781 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.hi) - (1 : Rat)) = N3.frac (-58747922781) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85970446282475995706341457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1444051288044270925631 : Int) * (-58747922781 : Int) * (85970446282475995706341457920000 : Int) = (-84835013561828416848413381699811 : Int) * 1251034646447456845000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.hi) - (1 : Rat))) = N3.frac (-84835013561828416848413381699811) (85970446282475995706341457920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (832235728575 : Int) * (2149261157061899892658536448 : Int) = (214181942215202585232421875 : Int) * 250206929289491369 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082P08AtanValue.hi) = N3.frac (214181942215202585232421875) (2149261157061899892658536448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85970446282475995706341457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85970446282475995706341457920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-84835013561828416848413381699811 : Int) * 2149261157061899892658536448 + (214181942215202585232421875 : Int) * 85970446282475995706341457920000) * (85970446282475995706341457920000 : Int) = (-76267735873220313439116506699811 : Int) * 85970446282475995706341457920000 * 2149261157061899892658536448 := rfl
  have hBridge77 : ((q11EdgeS000G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P08AtanValue.hi)) = N3.frac (-76267735873220313439116506699811) (85970446282475995706341457920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-975419649601 : Int) * 2751054281039231862602926653440000 ≤ (-2440567552952793365624604055407891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203612830259364178527232232259584 rfl
  have hInt80 : (-2440567552952793365624604055407891 : Int) * 1099511627776 < ((-975419649601 : Int)+1) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2547441450779867684075694421180415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P08AtanValue.lo))) = N3.frac (-975419649601) 1099511627776 := root129_rdn_cert (-975419649601 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85970446282475995706341457920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-975419647598 : Int)-1) * 85970446282475995706341457920000 < (-76267735873220313439116506699811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26999744544303021070285132529663 rfl
  have hInt84 : (-76267735873220313439116506699811 : Int) * 1099511627776 ≤ (-975419647598 : Int) * 85970446282475995706341457920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58970701738172974636056325390336 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P08AtanValue.hi))) = N3.frac (-975419647598) 1099511627776 := root129_rup_cert (-975419647598 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082P08.g.lo = N3.frac (-975419649601) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-975419649601 : Int) * 1099511627776 = (-975419649601 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P08AtanValue.lo))) = q11EdgeS000G037082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082P08.g.hi = N3.frac (-487709823799) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-975419647598 : Int) * 549755813888 = (-487709823799 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P08AtanValue.hi))) = q11EdgeS000G037082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082P08.l.lo = N3.frac (319089723091) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319089723091 : Int) * 2199023255552 = (319089723091 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.lo) = q11EdgeS000G037082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082P08.l.hi = N3.frac (9971553955) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (9971553955 : Int) * 68719476736 = (9971553955 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P08LogValue.hi) = q11EdgeS000G037082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082P08.a.lo = N3.frac (416117864287) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (416117864287 : Int) * 274877906944 = (416117864287 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G037082P08AtanValue.lo = q11EdgeS000G037082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082P08.a.hi = N3.frac (832235728575) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832235728575 : Int) * 549755813888 = (832235728575 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G037082P08AtanValue.hi = q11EdgeS000G037082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082P08_exact : edge (q11EdgeS000G037082X - pinnedEdge 8) q11EdgeS000G037082Y = q11EdgeS000G037082P08 := by
  rw [q11EdgeS000G037082P08U_exact]
  exact q11EdgeS000G037082P08AtU_exact

end Li2Lean.P0.Q11Data
end
