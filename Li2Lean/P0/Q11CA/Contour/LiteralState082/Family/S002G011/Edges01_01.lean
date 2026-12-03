/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G011.Coordinates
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
def q11EdgeS002G011082P01U : Rat := ((79250186672220480343 : Rat) / 39255523282139222500)
def q11EdgeS002G011082P01LogArgument : Rat := ((6320132454529694867586827413573649397649 : Rat) / 1540996108154574555704275872904506250000)
def q11EdgeS002G011082P01AtanArgument : Rat := ((11321455238888640049 : Rat) / 898301878125000000)
theorem q11EdgeS002G011082P01U_exact : q11EdgeS002G011082X - pinnedEdge 1 = q11EdgeS002G011082P01U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 32 - (12 : Int) * 78511046564278445000) * (39255523282139222500 : Int) = (79250186672220480343 : Int) * 78511046564278445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G011082X - pinnedEdge 1) = N3.frac (79250186672220480343) (39255523282139222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082P01U = N3.frac (79250186672220480343) (39255523282139222500) := rfl
  have hInt9 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79250186672220480343 : Int) * 39255523282139222500 = (79250186672220480343 : Int) * 39255523282139222500 := rfl
  have hBridge12 : (q11EdgeS002G011082X - pinnedEdge 1) = q11EdgeS002G011082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082P01LogArgument_exact : q11EdgeS002G011082P01U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082P01LogArgument := by
  have hBridge1 : q11EdgeS002G011082P01U = N3.frac (79250186672220480343) (39255523282139222500) := rfl
  have hInt2 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79250186672220480343 : Int) * (79250186672220480343 : Int) * (1540996108154574555704275872904506250000 : Int) = (6280592087581792652264561788573649397649 : Int) * 39255523282139222500 * 39255523282139222500 := rfl
  have hBridge6 : (q11EdgeS002G011082P01U * q11EdgeS002G011082P01U) = N3.frac (6280592087581792652264561788573649397649) (1540996108154574555704275872904506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01U ^ 2) = (q11EdgeS002G011082P01U * q11EdgeS002G011082P01U) := pow_two q11EdgeS002G011082P01U
  have hBridge8 : (q11EdgeS002G011082P01U ^ 2) = N3.frac (6280592087581792652264561788573649397649) (1540996108154574555704275872904506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt10 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2515245258750000 : Int) * (2515245258750000 : Int) * (246559377304731928912684139664721 : Int) = (6326458711664354451562500000000 : Int) * 15702209312855689 * 15702209312855689 := rfl
  have hBridge14 : (q11EdgeS002G011082Y * q11EdgeS002G011082Y) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G011082Y ^ 2) = (q11EdgeS002G011082Y * q11EdgeS002G011082Y) := pow_two q11EdgeS002G011082Y
  have hBridge16 : (q11EdgeS002G011082Y ^ 2) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := hBridge15.trans hBridge14
  have hInt17 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6280592087581792652264561788573649397649 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 1540996108154574555704275872904506250000) * (1540996108154574555704275872904506250000 : Int) = (6320132454529694867586827413573649397649 : Int) * 1540996108154574555704275872904506250000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082P01U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (6320132454529694867586827413573649397649) (1540996108154574555704275872904506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082P01LogArgument = N3.frac (6320132454529694867586827413573649397649) (1540996108154574555704275872904506250000) := rfl
  have hInt23 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6320132454529694867586827413573649397649 : Int) * 1540996108154574555704275872904506250000 = (6320132454529694867586827413573649397649 : Int) * 1540996108154574555704275872904506250000 := rfl
  have hBridge26 : ((q11EdgeS002G011082P01U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082P01AtanArgument_exact : q11EdgeS002G011082P01U / q11EdgeS002G011082Y = q11EdgeS002G011082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G011082P01U = N3.frac (79250186672220480343) (39255523282139222500) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (898301878125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79250186672220480343 : Int) * 15702209312855689 * (898301878125000000 : Int) = (11321455238888640049 : Int) * 39255523282139222500 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082P01U / q11EdgeS002G011082Y) = N3.frac (11321455238888640049) (898301878125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082P01AtanArgument = N3.frac (11321455238888640049) (898301878125000000) := rfl
  have hInt10 : (898301878125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (898301878125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11321455238888640049 : Int) * 898301878125000000 = (11321455238888640049 : Int) * 898301878125000000 := rfl
  have hBridge13 : (q11EdgeS002G011082P01U / q11EdgeS002G011082Y) = q11EdgeS002G011082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082P01LogK : Int := 2
def q11EdgeS002G011082P01LogDown : Rat := ((1127364807423 : Rat) / 1099511627776)
def q11EdgeS002G011082P01LogUp : Rat := ((4403768779 : Rat) / 4294967296)
def q11EdgeS002G011082P01LogY : Rat := ((27853179647 : Rat) / 2226876435199)
theorem q11EdgeS002G011082P01LogK_exact : logRed q11EdgeS002G011082P01LogArgument = q11EdgeS002G011082P01LogK := by
  have hBridge1 : q11EdgeS002G011082P01LogArgument = N3.frac (6320132454529694867586827413573649397649) (1540996108154574555704275872904506250000) := rfl
  have hInt2 : (1540996108154574555704275872904506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (469249051377824616284897879367259204849 : Int) * 6320132454529694867586827413573649397649 + (-1924544872745892696829226949346682643768 : Int) * 1540996108154574555704275872904506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082P01LogArgument.num = (6320132454529694867586827413573649397649 : Int) ∧ q11EdgeS002G011082P01LogArgument.den = (1540996108154574555704275872904506250000 : Nat) := N3.canonical hInt2 (469249051377824616284897879367259204849) (-1924544872745892696829226949346682643768) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6320132454529694867586827413573649397649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6320132454529694867586827413573649397649 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6320132454529694867586827413573649397649 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1540996108154574555704275872904506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1540996108154574555704275872904506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1540996108154574555704275872904506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6320132454529694867586827413573649397649 : Int) * 1 * (6163984432618298222817103491618025000000 : Int) = (6320132454529694867586827413573649397649 : Int) * 1540996108154574555704275872904506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082P01LogArgument / pow2z (2 : Int)) = N3.frac (6320132454529694867586827413573649397649) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6320132454529694867586827413573649397649 : Int) * 3 ≤ (4 : Int) * 6163984432618298222817103491618025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5695540366884108288507931725751151807053 rfl
  have hBridge42 : (q11EdgeS002G011082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt45 : (2 : Int) * 6163984432618298222817103491618025000000 ≤ (6320132454529694867586827413573649397649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6632428498352488157126275257484898192947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G011082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G011082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6320132454529694867586827413573649397649 : Int) - (Nat.log2 1540996108154574555704275872904506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G011082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G011082P01LogDown_exact : rdn (q11EdgeS002G011082P01LogArgument / pow2z q11EdgeS002G011082P01LogK) = q11EdgeS002G011082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P01LogArgument = N3.frac (6320132454529694867586827413573649397649) (1540996108154574555704275872904506250000) := rfl
  have hInt10 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6320132454529694867586827413573649397649 : Int) * 1 * (6163984432618298222817103491618025000000 : Int) = (6320132454529694867586827413573649397649 : Int) * 1540996108154574555704275872904506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P01LogArgument / pow2z q11EdgeS002G011082P01LogK) = N3.frac (6320132454529694867586827413573649397649) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6163984432618298222817103491618025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1127364807423 : Int) * 6163984432618298222817103491618025000000 ≤ (6320132454529694867586827413573649397649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2773412756798368135327557669174322498624 rfl
  have hInt18 : (6320132454529694867586827413573649397649 : Int) * 1099511627776 < ((1127364807423 : Int)+1) * 6163984432618298222817103491618025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3390571675819930087489545822443702501375 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082P01LogArgument / pow2z q11EdgeS002G011082P01LogK)) = N3.frac (1127364807423) 1099511627776 := root129_rdn_cert (1127364807423 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P01LogDown = N3.frac (1127364807423) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127364807423 : Int) * 1099511627776 = (1127364807423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082P01LogArgument / pow2z q11EdgeS002G011082P01LogK)) = q11EdgeS002G011082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P01LogUp_exact : rup (q11EdgeS002G011082P01LogArgument / pow2z q11EdgeS002G011082P01LogK) = q11EdgeS002G011082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P01LogArgument = N3.frac (6320132454529694867586827413573649397649) (1540996108154574555704275872904506250000) := rfl
  have hInt10 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6320132454529694867586827413573649397649 : Int) * 1 * (6163984432618298222817103491618025000000 : Int) = (6320132454529694867586827413573649397649 : Int) * 1540996108154574555704275872904506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P01LogArgument / pow2z q11EdgeS002G011082P01LogK) = N3.frac (6320132454529694867586827413573649397649) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6163984432618298222817103491618025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1127364807424 : Int)-1) * 6163984432618298222817103491618025000000 < (6320132454529694867586827413573649397649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2773412756798368135327557669174322498623 rfl
  have hInt18 : (6320132454529694867586827413573649397649 : Int) * 1099511627776 ≤ (1127364807424 : Int) * 6163984432618298222817103491618025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3390571675819930087489545822443702501376 rfl
  have hBridge19 : (rup (q11EdgeS002G011082P01LogArgument / pow2z q11EdgeS002G011082P01LogK)) = N3.frac (1127364807424) 1099511627776 := root129_rup_cert (1127364807424 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P01LogUp = N3.frac (4403768779) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127364807424 : Int) * 4294967296 = (4403768779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082P01LogArgument / pow2z q11EdgeS002G011082P01LogK)) = q11EdgeS002G011082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P01LogY_exact : logCoordinate q11EdgeS002G011082P01LogDown = q11EdgeS002G011082P01LogY := by
  have hBridge1 : q11EdgeS002G011082P01LogDown = N3.frac (1127364807423) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1127364807423 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (27853179647 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082P01LogDown - (1 : Rat)) = N3.frac (27853179647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1127364807423 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2226876435199 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082P01LogDown + (1 : Rat)) = N3.frac (2226876435199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27853179647 : Int) * 1099511627776 * (2226876435199 : Int) = (27853179647 : Int) * 1099511627776 * (2226876435199 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082P01LogDown - (1 : Rat)) / (q11EdgeS002G011082P01LogDown + (1 : Rat))) = N3.frac (27853179647) (2226876435199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082P01LogDown = ((q11EdgeS002G011082P01LogDown - (1 : Rat)) / (q11EdgeS002G011082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082P01LogDown = N3.frac (27853179647) (2226876435199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt23 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27853179647 : Int) * 2226876435199 = (27853179647 : Int) * 2226876435199 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082P01LogDown = q11EdgeS002G011082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082P01LogH0 : Rat := ((10391711566925189230191052994800823177024928756874953784561373168470552063993547982716414936164502408408880154023400126211273068 : Rat) / 10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465)
def q11EdgeS002G011082P01LogH1 : Rat := ((698540690458967057871686820767351717070220788887700696921349170227579765630637763676351721505977271267 : Rat) / 2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465)
def q11EdgeS002G011082P01LogH2 : Rat := ((84519804871149950642528699525657856921005521929450578087728668737955821078368 : Rat) / 422551800429722603760709092835157688424156636825824163187642369546639616195465)
def q11EdgeS002G011082P01LogH3 : Rat := ((2434851733666017276337712659304782008457561205370095 : Rat) / 17041888243593466337472649483878893004798531153946293)
def q11EdgeS002G011082P01LogH4 : Rat := ((54555747430638699003267092 : Rat) / 490938887106815998570790499)
def q11EdgeS002G011082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P01LogP1 : Rat := ((775799616448055044609 : Rat) / 4958978657644606046169601)
def q11EdgeS002G011082P01LogP2 : Rat := ((601865044880949319309803463287572979962881 : Rat) / 24591469326974698899671932877170119776044056499201)
def q11EdgeS002G011082P01LogP3 : Rat := ((466926670972131917168738446211591391261514979386307709619158529 : Rat) / 121948571552589496034836679028905537784749390137322990818944406795566988801)
def q11EdgeS002G011082P01LogP4 : Rat := ((362241532249547138432401525318261053587177004450703903654236509318537557112137820161 : Rat) / 604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401)
def q11EdgeS002G011082P01LogP5 : Rat := ((281026841780754432061059300530099166918160441864196311584196809795751235783728379162501654403592874562049 : Rat) / 2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001)
def q11EdgeS002G011082P01LogP6 : Rat := ((218020516065117538713670205959271914847836693805343936507317866214759412225012743730316481087666005929411889074957406033443841 : Rat) / 14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601)
theorem q11EdgeS002G011082P01LogH6_exact : hsum (q11EdgeS002G011082P01LogY ^ 2) 6 0 = q11EdgeS002G011082P01LogH6 := by
  have hBridge1 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt2 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge6 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge8 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082P01LogH5_exact : hsum (q11EdgeS002G011082P01LogY ^ 2) 5 1 = q11EdgeS002G011082P01LogH5 := by
  have hBridge1 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt2 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge6 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge8 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (775799616448055044609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4958978657644606046169601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH6)) = q11EdgeS002G011082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 5 0 q11EdgeS002G011082P01LogH6 q11EdgeS002G011082P01LogH5 q11EdgeS002G011082P01LogH6_exact hBridge32
theorem q11EdgeS002G011082P01LogH4_exact : hsum (q11EdgeS002G011082P01LogY ^ 2) 4 2 = q11EdgeS002G011082P01LogH4 := by
  have hBridge1 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt2 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge6 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge8 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P01LogH4 = N3.frac (54555747430638699003267092) (490938887106815998570790499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54548765234090666507865611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (775799616448055044609 : Int) * (1 : Int) * (54548765234090666507865611 : Int) = (775799616448055044609 : Int) * 4958978657644606046169601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH5) = N3.frac (775799616448055044609) (54548765234090666507865611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54548765234090666507865611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490938887106815998570790499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54548765234090666507865611 + (775799616448055044609 : Int) * 9) * (490938887106815998570790499 : Int) = (54555747430638699003267092 : Int) * 9 * 54548765234090666507865611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH5)) = N3.frac (54555747430638699003267092) (490938887106815998570790499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490938887106815998570790499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490938887106815998570790499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54555747430638699003267092 : Int) * 490938887106815998570790499 = (54555747430638699003267092 : Int) * 490938887106815998570790499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH5)) = q11EdgeS002G011082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 4 1 q11EdgeS002G011082P01LogH5 q11EdgeS002G011082P01LogH4 q11EdgeS002G011082P01LogH5_exact hBridge32
theorem q11EdgeS002G011082P01LogH3_exact : hsum (q11EdgeS002G011082P01LogY ^ 2) 3 3 = q11EdgeS002G011082P01LogH3 := by
  have hBridge1 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt2 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge6 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge8 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P01LogH3 = N3.frac (2434851733666017276337712659304782008457561205370095) (17041888243593466337472649483878893004798531153946293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P01LogH4 = N3.frac (54555747430638699003267092) (490938887106815998570790499) := rfl
  have hInt19 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490938887106815998570790499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2434555463370495191067521354839841857828361593420899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (775799616448055044609 : Int) * (54555747430638699003267092 : Int) * (2434555463370495191067521354839841857828361593420899 : Int) = (42324327931726467170186352134307232742801707028 : Int) * 4958978657644606046169601 * 490938887106815998570790499 := rfl
  have hBridge23 : ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH4) = N3.frac (42324327931726467170186352134307232742801707028) (2434555463370495191067521354839841857828361593420899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2434555463370495191067521354839841857828361593420899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17041888243593466337472649483878893004798531153946293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2434555463370495191067521354839841857828361593420899 + (42324327931726467170186352134307232742801707028 : Int) * 7) * (17041888243593466337472649483878893004798531153946293 : Int) = (2434851733666017276337712659304782008457561205370095 : Int) * 7 * 2434555463370495191067521354839841857828361593420899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH4)) = N3.frac (2434851733666017276337712659304782008457561205370095) (17041888243593466337472649483878893004798531153946293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17041888243593466337472649483878893004798531153946293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17041888243593466337472649483878893004798531153946293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2434851733666017276337712659304782008457561205370095 : Int) * 17041888243593466337472649483878893004798531153946293 = (2434851733666017276337712659304782008457561205370095 : Int) * 17041888243593466337472649483878893004798531153946293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH4)) = q11EdgeS002G011082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 3 2 q11EdgeS002G011082P01LogH4 q11EdgeS002G011082P01LogH3 q11EdgeS002G011082P01LogH4_exact hBridge32
theorem q11EdgeS002G011082P01LogH2_exact : hsum (q11EdgeS002G011082P01LogY ^ 2) 2 4 = q11EdgeS002G011082P01LogH2 := by
  have hBridge1 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt2 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge6 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge8 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P01LogH2 = N3.frac (84519804871149950642528699525657856921005521929450578087728668737955821078368) (422551800429722603760709092835157688424156636825824163187642369546639616195465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P01LogH3 = N3.frac (2434851733666017276337712659304782008457561205370095) (17041888243593466337472649483878893004798531153946293) := rfl
  have hInt19 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17041888243593466337472649483878893004798531153946293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84510360085944520752141818567031537684831327365164832637528473909327923239093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (775799616448055044609 : Int) * (2434851733666017276337712659304782008457561205370095 : Int) * (84510360085944520752141818567031537684831327365164832637528473909327923239093 : Int) = (1888957041085978077376191725263847234838912857149090040038965725579567855 : Int) * 4958978657644606046169601 * 17041888243593466337472649483878893004798531153946293 := rfl
  have hBridge23 : ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH3) = N3.frac (1888957041085978077376191725263847234838912857149090040038965725579567855) (84510360085944520752141818567031537684831327365164832637528473909327923239093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84510360085944520752141818567031537684831327365164832637528473909327923239093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (422551800429722603760709092835157688424156636825824163187642369546639616195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84510360085944520752141818567031537684831327365164832637528473909327923239093 + (1888957041085978077376191725263847234838912857149090040038965725579567855 : Int) * 5) * (422551800429722603760709092835157688424156636825824163187642369546639616195465 : Int) = (84519804871149950642528699525657856921005521929450578087728668737955821078368 : Int) * 5 * 84510360085944520752141818567031537684831327365164832637528473909327923239093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH3)) = N3.frac (84519804871149950642528699525657856921005521929450578087728668737955821078368) (422551800429722603760709092835157688424156636825824163187642369546639616195465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422551800429722603760709092835157688424156636825824163187642369546639616195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (422551800429722603760709092835157688424156636825824163187642369546639616195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84519804871149950642528699525657856921005521929450578087728668737955821078368 : Int) * 422551800429722603760709092835157688424156636825824163187642369546639616195465 = (84519804871149950642528699525657856921005521929450578087728668737955821078368 : Int) * 422551800429722603760709092835157688424156636825824163187642369546639616195465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH3)) = q11EdgeS002G011082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 2 3 q11EdgeS002G011082P01LogH3 q11EdgeS002G011082P01LogH2 q11EdgeS002G011082P01LogH3_exact hBridge32
theorem q11EdgeS002G011082P01LogH1_exact : hsum (q11EdgeS002G011082P01LogY ^ 2) 1 5 = q11EdgeS002G011082P01LogH1 := by
  have hBridge1 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt2 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge6 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge8 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P01LogH1 = N3.frac (698540690458967057871686820767351717070220788887700696921349170227579765630637763676351721505977271267) (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P01LogH2 = N3.frac (84519804871149950642528699525657856921005521929450578087728668737955821078368) (422551800429722603760709092835157688424156636825824163187642369546639616195465) := rfl
  have hInt19 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (422551800429722603760709092835157688424156636825824163187642369546639616195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (775799616448055044609 : Int) * (84519804871149950642528699525657856921005521929450578087728668737955821078368 : Int) * (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 : Int) = (65570432201302586128779784993251092225230414469559806088673222035055437204435579451427396724918112 : Int) * 4958978657644606046169601 * 422551800429722603760709092835157688424156636825824163187642369546639616195465 := rfl
  have hBridge23 : ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH2) = N3.frac (65570432201302586128779784993251092225230414469559806088673222035055437204435579451427396724918112) (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 + (65570432201302586128779784993251092225230414469559806088673222035055437204435579451427396724918112 : Int) * 3) * (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 : Int) = (698540690458967057871686820767351717070220788887700696921349170227579765630637763676351721505977271267 : Int) * 3 * 2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH2)) = N3.frac (698540690458967057871686820767351717070220788887700696921349170227579765630637763676351721505977271267) (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (698540690458967057871686820767351717070220788887700696921349170227579765630637763676351721505977271267 : Int) * 2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 = (698540690458967057871686820767351717070220788887700696921349170227579765630637763676351721505977271267 : Int) * 2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH2)) = q11EdgeS002G011082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 1 4 q11EdgeS002G011082P01LogH2 q11EdgeS002G011082P01LogH1 q11EdgeS002G011082P01LogH2_exact hBridge32
theorem q11EdgeS002G011082P01LogH0_exact : hsum (q11EdgeS002G011082P01LogY ^ 2) 0 6 = q11EdgeS002G011082P01LogH0 := by
  have hBridge1 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt2 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge6 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge8 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P01LogH0 = N3.frac (10391711566925189230191052994800823177024928756874953784561373168470552063993547982716414936164502408408880154023400126211273068) (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P01LogH1 = N3.frac (698540690458967057871686820767351717070220788887700696921349170227579765630637763676351721505977271267) (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465) := rfl
  have hInt19 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (775799616448055044609 : Int) * (698540690458967057871686820767351717070220788887700696921349170227579765630637763676351721505977271267 : Int) * (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 : Int) = (541927599731426187478298558622332410517011094256985790145072975715010506216402161466953582046403879171401024409675778949603 : Int) * 4958978657644606046169601 * 2095425360080297265856674122947075397933986675419693411345781491016634130580299984290700882327757059465 := rfl
  have hBridge23 : ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH1) = N3.frac (541927599731426187478298558622332410517011094256985790145072975715010506216402161466953582046403879171401024409675778949603) (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 + (541927599731426187478298558622332410517011094256985790145072975715010506216402161466953582046403879171401024409675778949603 : Int) * 1) * (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 : Int) = (10391711566925189230191052994800823177024928756874953784561373168470552063993547982716414936164502408408880154023400126211273068 : Int) * 1 * 10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH1)) = N3.frac (10391711566925189230191052994800823177024928756874953784561373168470552063993547982716414936164502408408880154023400126211273068) (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10391711566925189230191052994800823177024928756874953784561373168470552063993547982716414936164502408408880154023400126211273068 : Int) * 10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 = (10391711566925189230191052994800823177024928756874953784561373168470552063993547982716414936164502408408880154023400126211273068 : Int) * 10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P01LogY ^ 2) * q11EdgeS002G011082P01LogH1)) = q11EdgeS002G011082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 0 5 q11EdgeS002G011082P01LogH1 q11EdgeS002G011082P01LogH0 q11EdgeS002G011082P01LogH1_exact hBridge32
theorem q11EdgeS002G011082P01LogP0_exact : (q11EdgeS002G011082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P01LogP0 := by
  have hBridge1 : q11EdgeS002G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082P01LogP1_exact : (q11EdgeS002G011082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P01LogP1 := by
  have hBridge1 : q11EdgeS002G011082P01LogP1 = N3.frac (775799616448055044609) (4958978657644606046169601) := rfl
  have hBridge2 : q11EdgeS002G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt4 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge8 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge10 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (775799616448055044609 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 1 * 4958978657644606046169601 := rfl
  have hBridge15 : (q11EdgeS002G011082P01LogP0 * (q11EdgeS002G011082P01LogY ^ 2)) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (775799616448055044609 : Int) * 4958978657644606046169601 = (775799616448055044609 : Int) * 4958978657644606046169601 := rfl
  have hBridge19 : (q11EdgeS002G011082P01LogP0 * (q11EdgeS002G011082P01LogY ^ 2)) = q11EdgeS002G011082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 0 q11EdgeS002G011082P01LogP0 q11EdgeS002G011082P01LogP1 q11EdgeS002G011082P01LogP0_exact hBridge19
theorem q11EdgeS002G011082P01LogP2_exact : (q11EdgeS002G011082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P01LogP2 := by
  have hBridge1 : q11EdgeS002G011082P01LogP2 = N3.frac (601865044880949319309803463287572979962881) (24591469326974698899671932877170119776044056499201) := rfl
  have hBridge2 : q11EdgeS002G011082P01LogP1 = N3.frac (775799616448055044609) (4958978657644606046169601) := rfl
  have hBridge3 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt4 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge8 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge10 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge9.trans hBridge8
  have hInt11 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24591469326974698899671932877170119776044056499201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (775799616448055044609 : Int) * (775799616448055044609 : Int) * (24591469326974698899671932877170119776044056499201 : Int) = (601865044880949319309803463287572979962881 : Int) * 4958978657644606046169601 * 4958978657644606046169601 := rfl
  have hBridge15 : (q11EdgeS002G011082P01LogP1 * (q11EdgeS002G011082P01LogY ^ 2)) = N3.frac (601865044880949319309803463287572979962881) (24591469326974698899671932877170119776044056499201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24591469326974698899671932877170119776044056499201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24591469326974698899671932877170119776044056499201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601865044880949319309803463287572979962881 : Int) * 24591469326974698899671932877170119776044056499201 = (601865044880949319309803463287572979962881 : Int) * 24591469326974698899671932877170119776044056499201 := rfl
  have hBridge19 : (q11EdgeS002G011082P01LogP1 * (q11EdgeS002G011082P01LogY ^ 2)) = q11EdgeS002G011082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 1 q11EdgeS002G011082P01LogP1 q11EdgeS002G011082P01LogP2 q11EdgeS002G011082P01LogP1_exact hBridge19
theorem q11EdgeS002G011082P01LogP3_exact : (q11EdgeS002G011082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P01LogP3 := by
  have hBridge1 : q11EdgeS002G011082P01LogP3 = N3.frac (466926670972131917168738446211591391261514979386307709619158529) (121948571552589496034836679028905537784749390137322990818944406795566988801) := rfl
  have hBridge2 : q11EdgeS002G011082P01LogP2 = N3.frac (601865044880949319309803463287572979962881) (24591469326974698899671932877170119776044056499201) := rfl
  have hBridge3 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt4 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge8 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge10 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge9.trans hBridge8
  have hInt11 : (24591469326974698899671932877170119776044056499201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121948571552589496034836679028905537784749390137322990818944406795566988801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601865044880949319309803463287572979962881 : Int) * (775799616448055044609 : Int) * (121948571552589496034836679028905537784749390137322990818944406795566988801 : Int) = (466926670972131917168738446211591391261514979386307709619158529 : Int) * 24591469326974698899671932877170119776044056499201 * 4958978657644606046169601 := rfl
  have hBridge15 : (q11EdgeS002G011082P01LogP2 * (q11EdgeS002G011082P01LogY ^ 2)) = N3.frac (466926670972131917168738446211591391261514979386307709619158529) (121948571552589496034836679028905537784749390137322990818944406795566988801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121948571552589496034836679028905537784749390137322990818944406795566988801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121948571552589496034836679028905537784749390137322990818944406795566988801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (466926670972131917168738446211591391261514979386307709619158529 : Int) * 121948571552589496034836679028905537784749390137322990818944406795566988801 = (466926670972131917168738446211591391261514979386307709619158529 : Int) * 121948571552589496034836679028905537784749390137322990818944406795566988801 := rfl
  have hBridge19 : (q11EdgeS002G011082P01LogP2 * (q11EdgeS002G011082P01LogY ^ 2)) = q11EdgeS002G011082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 2 q11EdgeS002G011082P01LogP2 q11EdgeS002G011082P01LogP3 q11EdgeS002G011082P01LogP2_exact hBridge19
theorem q11EdgeS002G011082P01LogP4_exact : (q11EdgeS002G011082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P01LogP4 := by
  have hBridge1 : q11EdgeS002G011082P01LogP4 = N3.frac (362241532249547138432401525318261053587177004450703903654236509318537557112137820161) (604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401) := rfl
  have hBridge2 : q11EdgeS002G011082P01LogP3 = N3.frac (466926670972131917168738446211591391261514979386307709619158529) (121948571552589496034836679028905537784749390137322990818944406795566988801) := rfl
  have hBridge3 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt4 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge8 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge10 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge9.trans hBridge8
  have hInt11 : (121948571552589496034836679028905537784749390137322990818944406795566988801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (466926670972131917168738446211591391261514979386307709619158529 : Int) * (775799616448055044609 : Int) * (604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401 : Int) = (362241532249547138432401525318261053587177004450703903654236509318537557112137820161 : Int) * 121948571552589496034836679028905537784749390137322990818944406795566988801 * 4958978657644606046169601 := rfl
  have hBridge15 : (q11EdgeS002G011082P01LogP3 * (q11EdgeS002G011082P01LogY ^ 2)) = N3.frac (362241532249547138432401525318261053587177004450703903654236509318537557112137820161) (604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (362241532249547138432401525318261053587177004450703903654236509318537557112137820161 : Int) * 604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401 = (362241532249547138432401525318261053587177004450703903654236509318537557112137820161 : Int) * 604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401 := rfl
  have hBridge19 : (q11EdgeS002G011082P01LogP3 * (q11EdgeS002G011082P01LogY ^ 2)) = q11EdgeS002G011082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 3 q11EdgeS002G011082P01LogP3 q11EdgeS002G011082P01LogP4 q11EdgeS002G011082P01LogP3_exact hBridge19
theorem q11EdgeS002G011082P01LogP5_exact : (q11EdgeS002G011082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P01LogP5 := by
  have hBridge1 : q11EdgeS002G011082P01LogP5 = N3.frac (281026841780754432061059300530099166918160441864196311584196809795751235783728379162501654403592874562049) (2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001) := rfl
  have hBridge2 : q11EdgeS002G011082P01LogP4 = N3.frac (362241532249547138432401525318261053587177004450703903654236509318537557112137820161) (604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401) := rfl
  have hBridge3 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt4 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge8 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge10 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge9.trans hBridge8
  have hInt11 : (604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (362241532249547138432401525318261053587177004450703903654236509318537557112137820161 : Int) * (775799616448055044609 : Int) * (2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001 : Int) = (281026841780754432061059300530099166918160441864196311584196809795751235783728379162501654403592874562049 : Int) * 604740363659537450463686615569141528985277539803663322177714716022116632202106777573073847713638401 * 4958978657644606046169601 := rfl
  have hBridge15 : (q11EdgeS002G011082P01LogP4 * (q11EdgeS002G011082P01LogY ^ 2)) = N3.frac (281026841780754432061059300530099166918160441864196311584196809795751235783728379162501654403592874562049) (2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (281026841780754432061059300530099166918160441864196311584196809795751235783728379162501654403592874562049 : Int) * 2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001 = (281026841780754432061059300530099166918160441864196311584196809795751235783728379162501654403592874562049 : Int) * 2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001 := rfl
  have hBridge19 : (q11EdgeS002G011082P01LogP4 * (q11EdgeS002G011082P01LogY ^ 2)) = q11EdgeS002G011082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 4 q11EdgeS002G011082P01LogP4 q11EdgeS002G011082P01LogP5 q11EdgeS002G011082P01LogP4_exact hBridge19
theorem q11EdgeS002G011082P01LogP6_exact : (q11EdgeS002G011082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P01LogP6 := by
  have hBridge1 : q11EdgeS002G011082P01LogP6 = N3.frac (218020516065117538713670205959271914847836693805343936507317866214759412225012743730316481087666005929411889074957406033443841) (14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601) := rfl
  have hBridge2 : q11EdgeS002G011082P01LogP5 = N3.frac (281026841780754432061059300530099166918160441864196311584196809795751235783728379162501654403592874562049) (2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001) := rfl
  have hBridge3 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hInt4 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge8 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge10 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge9.trans hBridge8
  have hInt11 : (2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (281026841780754432061059300530099166918160441864196311584196809795751235783728379162501654403592874562049 : Int) * (775799616448055044609 : Int) * (14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601 : Int) = (218020516065117538713670205959271914847836693805343936507317866214759412225012743730316481087666005929411889074957406033443841 : Int) * 2998894556803883926119357776693275857031576261408570504695881124240934214570658464806622794396091198998472944588453232448001 * 4958978657644606046169601 := rfl
  have hBridge15 : (q11EdgeS002G011082P01LogP5 * (q11EdgeS002G011082P01LogY ^ 2)) = N3.frac (218020516065117538713670205959271914847836693805343936507317866214759412225012743730316481087666005929411889074957406033443841) (14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218020516065117538713670205959271914847836693805343936507317866214759412225012743730316481087666005929411889074957406033443841 : Int) * 14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601 = (218020516065117538713670205959271914847836693805343936507317866214759412225012743730316481087666005929411889074957406033443841 : Int) * 14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601 := rfl
  have hBridge19 : (q11EdgeS002G011082P01LogP5 * (q11EdgeS002G011082P01LogY ^ 2)) = q11EdgeS002G011082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01LogY ^ 2) 5 q11EdgeS002G011082P01LogP5 q11EdgeS002G011082P01LogP6 q11EdgeS002G011082P01LogP5_exact hBridge19
def q11EdgeS002G011082P01LogPositive : QI := ⟨((775876501743 : Rat) / 549755813888), ((48492281359 : Rat) / 34359738368)⟩
theorem q11EdgeS002G011082P01LogPositive_exact : logPos q11EdgeS002G011082P01LogArgument q11EdgeS002G011082P01LogK = q11EdgeS002G011082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082P01LogArgument q11EdgeS002G011082P01LogK q11EdgeS002G011082P01LogDown q11EdgeS002G011082P01LogUp q11EdgeS002G011082P01LogY q11EdgeS002G011082P01LogH0 q11EdgeS002G011082P01LogP6 q11EdgeS002G011082P01LogPositive
    q11EdgeS002G011082P01LogDown_exact q11EdgeS002G011082P01LogUp_exact q11EdgeS002G011082P01LogY_exact q11EdgeS002G011082P01LogH0_exact q11EdgeS002G011082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P01LogDown = N3.frac (1127364807423) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P01LogUp = N3.frac (4403768779) (4294967296) := rfl
  have hBridge6 : q11EdgeS002G011082P01LogY = N3.frac (27853179647) (2226876435199) := rfl
  have hBridge7 : q11EdgeS002G011082P01LogH0 = N3.frac (10391711566925189230191052994800823177024928756874953784561373168470552063993547982716414936164502408408880154023400126211273068) (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465) := rfl
  have hBridge8 : q11EdgeS002G011082P01LogP6 = N3.frac (218020516065117538713670205959271914847836693805343936507317866214759412225012743730316481087666005929411889074957406033443841) (14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1127364807423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127364807422 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2226876435199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226876435198 rfl
  have hInt15 : (0 : Int) * 2226876435199 ≤ (27853179647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27853179647 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G011082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27853179647 : Int) * (10391711566925189230191052994800823177024928756874953784561373168470552063993547982716414936164502408408880154023400126211273068 : Int) * (23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 : Int) = (289442209113375159037981035196284684933156623662614474076210461958415882867678932211514756272783922725776702360106793557125062239576846996 : Int) * 2226876435199 * 10391169639325457804003574696242200844614411745780696798771228095494837053487331580554947982582456004529708752998990450432323465 := rfl
  have hBridge21 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0) = N3.frac (289442209113375159037981035196284684933156623662614474076210461958415882867678932211514756272783922725776702360106793557125062239576846996) (23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (289442209113375159037981035196284684933156623662614474076210461958415882867678932211514756272783922725776702360106793557125062239576846996 : Int) * (23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 : Int) = (578884418226750318075962070392569369866313247325228948152420923916831765735357864423029512545567845451553404720213587114250124479153693992 : Int) * 1 * 23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) = N3.frac (578884418226750318075962070392569369866313247325228948152420923916831765735357864423029512545567845451553404720213587114250124479153693992) (23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33116890700710941845381759595806518594844059232864254442270454447998846003366941836766321061903378138226351973948514195712812834370186452546305916675692556537599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27853179647 : Int) * (218020516065117538713670205959271914847836693805343936507317866214759412225012743730316481087666005929411889074957406033443841 : Int) * (33116890700710941845381759595806518594844059232864254442270454447998846003366941836766321061903378138226351973948514195712812834370186452546305916675692556537599 : Int) = (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127 : Int) * 2226876435199 * 14871454103717040087472149579956177868680342758666295839309046159975349425946863235365322494000740980457770446000259496642776766614028081890459417601 := rfl
  have hBridge31 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) = N3.frac (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127) (33116890700710941845381759595806518594844059232864254442270454447998846003366941836766321061903378138226351973948514195712812834370186452546305916675692556537599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2226876435199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (27853179647 : Int) * (27853179647 : Int) * (4958978657644606046169601 : Int) = (775799616448055044609 : Int) * 2226876435199 * 2226876435199 := rfl
  have hBridge36 : (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) = N3.frac (775799616448055044609) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G011082P01LogY ^ 2) = (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogY) := pow_two q11EdgeS002G011082P01LogY
  have hBridge38 : (q11EdgeS002G011082P01LogY ^ 2) = N3.frac (775799616448055044609) (4958978657644606046169601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4958978657644606046169601 - (775799616448055044609 : Int) * 1) * (4958978657644606046169601 : Int) = (4958202858028157991124992 : Int) * 1 * 4958978657644606046169601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2)) = N3.frac (4958202858028157991124992) (4958978657644606046169601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33116890700710941845381759595806518594844059232864254442270454447998846003366941836766321061903378138226351973948514195712812834370186452546305916675692556537599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4958978657644606046169601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33111709780832620203863031535844941312538726285619978113125428040855603993441251805250687549490761449944451387047291275369468419550519459533766817039991500177408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4958202858028157991124992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127 : Int) * 4958978657644606046169601 * (33111709780832620203863031535844941312538726285619978113125428040855603993441251805250687549490761449944451387047291275369468419550519459533766817039991500177408 : Int) = (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127 : Int) * 33116890700710941845381759595806518594844059232864254442270454447998846003366941836766321061903378138226351973948514195712812834370186452546305916675692556537599 * (4958202858028157991124992 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))) = N3.frac (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127) (33111709780832620203863031535844941312538726285619978113125428040855603993441251805250687549490761449944451387047291275369468419550519459533766817039991500177408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33111709780832620203863031535844941312538726285619978113125428040855603993441251805250687549490761449944451387047291275369468419550519459533766817039991500177408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16555854890416310101931515767922470656269363142809989056562714020427801996720625902625343774745380724972225693523645637684734209775259729766883408519995750088704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127 : Int) * (16555854890416310101931515767922470656269363142809989056562714020427801996720625902625343774745380724972225693523645637684734209775259729766883408519995750088704 : Int) = (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127 : Int) * 1 * 33111709780832620203863031535844941312538726285619978113125428040855603993441251805250687549490761449944451387047291275369468419550519459533766817039991500177408 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2)))) = N3.frac (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127) (16555854890416310101931515767922470656269363142809989056562714020427801996720625902625343774745380724972225693523645637684734209775259729766883408519995750088704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G011082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G011082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G011082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G011082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((4403768779 : Int) * 1099511627776 - (1127364807423 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G011082P01LogUp - q11EdgeS002G011082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1127364807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1127364807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1127364807423 : Int) = (1 : Int) * 1099511627776 * (1127364807423 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G011082P01LogUp - q11EdgeS002G011082P01LogDown) / q11EdgeS002G011082P01LogDown) = N3.frac (1) (1127364807423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16555854890416310101931515767922470656269363142809989056562714020427801996720625902625343774745380724972225693523645637684734209775259729766883408519995750088704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((578884418226750318075962070392569369866313247325228948152420923916831765735357864423029512545567845451553404720213587114250124479153693992 : Int) * 16555854890416310101931515767922470656269363142809989056562714020427801996720625902625343774745380724972225693523645637684734209775259729766883408519995750088704 - (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127 : Int) * 23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535) * (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 : Int) = (478371062819973490241237851377663313273852097954308200259239610317860024490491965432596293556773730201789991322329833557555060421958566670437458375216199961974659 : Int) * 23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 * 16555854890416310101931515767922470656269363142809989056562714020427801996720625902625343774745380724972225693523645637684734209775259729766883408519995750088704 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))))) = N3.frac (478371062819973490241237851377663313273852097954308200259239610317860024490491965432596293556773730201789991322329833557555060421958566670437458375216199961974659) (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G011082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((478371062819973490241237851377663313273852097954308200259239610317860024490491965432596293556773730201789991322329833557555060421958566670437458375216199961974659 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120) * (1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 : Int) = (2573691275027206381842560904720690425621413195848712819726842001971460539238813750728485541229039181658864334966968028636002762006648215680648761779409774691413228672783344894483 : Int) * 19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))))) + ((q11EdgeS002G011082P01LogK : Rat) * L2.lo)) = N3.frac (2573691275027206381842560904720690425621413195848712819726842001971460539238813750728485541229039181658864334966968028636002762006648215680648761779409774691413228672783344894483) (1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16555854890416310101931515767922470656269363142809989056562714020427801996720625902625343774745380724972225693523645637684734209775259729766883408519995750088704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((578884418226750318075962070392569369866313247325228948152420923916831765735357864423029512545567845451553404720213587114250124479153693992 : Int) * 16555854890416310101931515767922470656269363142809989056562714020427801996720625902625343774745380724972225693523645637684734209775259729766883408519995750088704 + (6072564600693368355962333541295090609578482101878776712160486257812405791587407937984877867899639219086876547462425279122632993458704127 : Int) * 23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535) * (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 : Int) = (478371062819973490241251879001890914954754370944788591918547736611515364464697056155851840214152297114126736390204681724151151106783204872832231657431089568508029 : Int) * 23139850803969154037548175249820751477961128146144512316473943464822856689579245841413096869594096369445370424368099454704575786142079644535 * 16555854890416310101931515767922470656269363142809989056562714020427801996720625902625343774745380724972225693523645637684734209775259729766883408519995750088704 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))))) = N3.frac (478371062819973490241251879001890914954754370944788591918547736611515364464697056155851840214152297114126736390204681724151151106783204872832231657431089568508029) (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1127364807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((478371062819973490241251879001890914954754370944788591918547736611515364464697056155851840214152297114126736390204681724151151106783204872832231657431089568508029 : Int) * 1127364807423 + (1 : Int) * 19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120) * (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 : Int) = (478371062836935180257229150226903099483386990884626323783628191248592661824495173858684938435244692374881786323250475794553989058549662275376653559546098443577469 : Int) * 19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 * 1127364807423 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))))) + ((q11EdgeS002G011082P01LogUp - q11EdgeS002G011082P01LogDown) / q11EdgeS002G011082P01LogDown)) = N3.frac (478371062836935180257229150226903099483386990884626323783628191248592661824495173858684938435244692374881786323250475794553989058549662275376653559546098443577469) (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G011082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((478371062836935180257229150226903099483386990884626323783628191248592661824495173858684938435244692374881786323250475794553989058549662275376653559546098443577469 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120) * (1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 : Int) = (2573691275028823974659317660897267179480456001935655400020532760656632020567269015565109387997503804920140230955487932935899457142587882145262765076158007385787724243317210840557 : Int) * 19122012398430838167730900711950453607991114429945537360329934693594111306212322917532272059830914737342920676019810711525868012290424987880750336840595091352453120 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))))) + ((q11EdgeS002G011082P01LogUp - q11EdgeS002G011082P01LogDown) / q11EdgeS002G011082P01LogDown)) + ((q11EdgeS002G011082P01LogK : Rat) * L2.hi)) = N3.frac (2573691275028823974659317660897267179480456001935655400020532760656632020567269015565109387997503804920140230955487932935899457142587882145262765076158007385787724243317210840557) (1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1551753003486 : Int) * 1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 ≤ (2573691275027206381842560904720690425621413195848712819726842001971460539238813750728485541229039181658864334966968028636002762006648215680648761779409774691413228672783344894483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1643014963231179726716314896949042355558228970926894528469973125681645808800474810797620629279173433259939574379864103136659590242545307619432040909489484639731613515022291959808 rfl
  have hInt114 : (2573691275027206381842560904720690425621413195848712819726842001971460539238813750728485541229039181658864334966968028636002762006648215680648761779409774691413228672783344894483 : Int) * 1099511627776 < ((1551753003486 : Int)+1) * 1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180602247007356933261683904468351672913824025703348521183073929905561156284776321932126385704090987949674290139237107603035769205928144746514760928488410272268386484977708040191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))))) + ((q11EdgeS002G011082P01LogK : Rat) * L2.lo))) = N3.frac (1551753003486) 1099511627776 := root129_rdn_cert (1551753003486 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1551753003488 : Int)-1) * 1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 < (2573691275028823974659317660897267179480456001935655400020532760656632020567269015565109387997503804920140230955487932935899457142587882145262765076158007385787724243317210840557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1597959864023628939491764814489893705003133412058157703518231019237477991828684138681208920571963157020714295615919829956808504628333723584964936514435532624324381217020268511231 rfl
  have hInt118 : (2573691275028823974659317660897267179480456001935655400020532760656632020567269015565109387997503804920140230955487932935899457142587882145262765076158007385787724243317210840557 : Int) * 1099511627776 ≤ (1551753003488 : Int) * 1823617210238536659977998801417394028472052996630243049653047055587206965085251132729747014983264421209613864519101210739695359448473452365946801837977894912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225657346214907720486233986927500323468919584572085346134816036349728973256566994048538094411301264188899568903181380782886854820139728780981865323542362287675618782979731488768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))))) + ((q11EdgeS002G011082P01LogUp - q11EdgeS002G011082P01LogDown) / q11EdgeS002G011082P01LogDown)) + ((q11EdgeS002G011082P01LogK : Rat) * L2.hi))) = N3.frac (1551753003488) 1099511627776 := root129_rup_cert (1551753003488 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G011082P01LogPositive.lo = N3.frac (775876501743) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G011082P01LogPositive.hi = N3.frac (48492281359) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1551753003486 : Int) * 549755813888 = (775876501743 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))))) + ((q11EdgeS002G011082P01LogK : Rat) * L2.lo))) = q11EdgeS002G011082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1551753003488 : Int) * 34359738368 = (48492281359 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P01LogY * q11EdgeS002G011082P01LogP6) / ((1 : Rat) - (q11EdgeS002G011082P01LogY ^ 2))))) + ((q11EdgeS002G011082P01LogUp - q11EdgeS002G011082P01LogDown) / q11EdgeS002G011082P01LogDown)) + ((q11EdgeS002G011082P01LogK : Rat) * L2.hi))) = q11EdgeS002G011082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G011082P01LogValue : QI := ⟨((775876501743 : Rat) / 549755813888), ((48492281359 : Rat) / 34359738368)⟩
theorem q11EdgeS002G011082P01LogValue_exact : logI q11EdgeS002G011082P01LogArgument = q11EdgeS002G011082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082P01LogArgument q11EdgeS002G011082P01LogK q11EdgeS002G011082P01LogPositive q11EdgeS002G011082P01LogValue q11EdgeS002G011082P01LogK_exact q11EdgeS002G011082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P01LogArgument = N3.frac (6320132454529694867586827413573649397649) (1540996108154574555704275872904506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1540996108154574555704275872904506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1540996108154574555704275872904506249999 rfl
  have hInt7 : (0 : Int) * 1540996108154574555704275872904506250000 < (6320132454529694867586827413573649397649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6320132454529694867586827413573649397648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P01LogPositive.lo = N3.frac (775876501743) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G011082P01LogPositive.hi = N3.frac (48492281359) (34359738368) := rfl
  have hBridge11 : q11EdgeS002G011082P01LogValue.lo = N3.frac (775876501743) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G011082P01LogValue.hi = N3.frac (48492281359) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (775876501743 : Int) * 549755813888 = (775876501743 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G011082P01LogPositive.lo = q11EdgeS002G011082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48492281359 : Int) * 34359738368 = (48492281359 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS002G011082P01LogPositive.hi = q11EdgeS002G011082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082P01AtanMagnitude : Rat := ((11321455238888640049 : Rat) / 898301878125000000)
def q11EdgeS002G011082P01AtanReduced : Rat := ((898301878125000000 : Rat) / 11321455238888640049)
def q11EdgeS002G011082P01AtanRatio : Rat := ((898301878125000000 : Rat) / 11321455238888640049)
def q11EdgeS002G011082P01AtanDown : Rat := ((87240848407 : Rat) / 1099511627776)
def q11EdgeS002G011082P01AtanUp : Rat := ((10905106051 : Rat) / 137438953472)
def q11EdgeS002G011082P01AtanIndex : Nat := 0
theorem q11EdgeS002G011082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082P01AtanArgument = q11EdgeS002G011082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082P01AtanArgument = N3.frac (11321455238888640049) (898301878125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (898301878125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898301878124999999 rfl
  have hInt5 : (0 : Int) * 898301878125000000 ≤ (11321455238888640049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11321455238888640049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082P01AtanMagnitude = N3.frac (11321455238888640049) (898301878125000000) := rfl
  have hInt8 : (898301878125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (898301878125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11321455238888640049 : Int) * 898301878125000000 = (11321455238888640049 : Int) * 898301878125000000 := rfl
  have hBridge11 : q11EdgeS002G011082P01AtanArgument = q11EdgeS002G011082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082P01AtanMagnitude = q11EdgeS002G011082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G011082P01AtanMagnitude = N3.frac (11321455238888640049) (898301878125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (898301878125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898301878124999999 rfl
  have hInt5 : (1 : Int) * 898301878125000000 < (11321455238888640049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10423153360763640048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (898301878125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 898301878125000000 * (11321455238888640049 : Int) = (898301878125000000 : Int) * 1 * (11321455238888640049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082P01AtanMagnitude) = N3.frac (898301878125000000) (11321455238888640049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082P01AtanReduced = N3.frac (898301878125000000) (11321455238888640049) := rfl
  have hInt14 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (898301878125000000 : Int) * 11321455238888640049 = (898301878125000000 : Int) * 11321455238888640049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082P01AtanMagnitude) = q11EdgeS002G011082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082P01AtanIndex_exact : atIdx q11EdgeS002G011082P01AtanReduced = q11EdgeS002G011082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G011082P01AtanReduced = N3.frac (898301878125000000) (11321455238888640049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11321455238888640049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11321455238888640048 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (898301878125000000 : Int) * 8 < (1 : Int) * 11321455238888640049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4135040213888640048 rfl
  have hBridge13 : q11EdgeS002G011082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082P01AtanIndex]
theorem q11EdgeS002G011082P01AtanRatio_exact : (q11EdgeS002G011082P01AtanReduced - (q11EdgeS002G011082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082P01AtanReduced * ((q11EdgeS002G011082P01AtanIndex : Rat) / 4)) = q11EdgeS002G011082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G011082P01AtanReduced = N3.frac (898301878125000000) (11321455238888640049) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((898301878125000000 : Int) * 1 - (0 : Int) * 11321455238888640049) * (11321455238888640049 : Int) = (898301878125000000 : Int) * 11321455238888640049 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082P01AtanReduced - ((q11EdgeS002G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (898301878125000000) (11321455238888640049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (898301878125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11321455238888640049 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082P01AtanReduced * ((q11EdgeS002G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082P01AtanReduced * ((q11EdgeS002G011082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (898301878125000000 : Int) * 1 * (11321455238888640049 : Int) = (898301878125000000 : Int) * 11321455238888640049 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P01AtanReduced - ((q11EdgeS002G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P01AtanReduced * ((q11EdgeS002G011082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (898301878125000000) (11321455238888640049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082P01AtanRatio = N3.frac (898301878125000000) (11321455238888640049) := rfl
  have hInt35 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11321455238888640049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (898301878125000000 : Int) * 11321455238888640049 = (898301878125000000 : Int) * 11321455238888640049 := rfl
  have hBridge38 : ((q11EdgeS002G011082P01AtanReduced - ((q11EdgeS002G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P01AtanReduced * ((q11EdgeS002G011082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082P01AtanDown_exact : rdn q11EdgeS002G011082P01AtanRatio = q11EdgeS002G011082P01AtanDown := by
  have hBridge1 : q11EdgeS002G011082P01AtanRatio = N3.frac (898301878125000000) (11321455238888640049) := rfl
  have hInt2 : 0 < (11321455238888640049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87240848407 : Int) * 11321455238888640049 ≤ (898301878125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8936899130801948057 rfl
  have hInt4 : (898301878125000000 : Int) * 1099511627776 < ((87240848407 : Int)+1) * 11321455238888640049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384556108086691991 rfl
  have hBridge5 : (rdn q11EdgeS002G011082P01AtanRatio) = N3.frac (87240848407) 1099511627776 := root129_rdn_cert (87240848407 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87240848407 : Int) * 1099511627776 = (87240848407 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082P01AtanRatio) = q11EdgeS002G011082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082P01AtanUp_exact : rup q11EdgeS002G011082P01AtanRatio = q11EdgeS002G011082P01AtanUp := by
  have hBridge1 : q11EdgeS002G011082P01AtanRatio = N3.frac (898301878125000000) (11321455238888640049) := rfl
  have hInt2 : 0 < (11321455238888640049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87240848408 : Int)-1) * 11321455238888640049 < (898301878125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8936899130801948056 rfl
  have hInt4 : (898301878125000000 : Int) * 1099511627776 ≤ (87240848408 : Int) * 11321455238888640049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2384556108086691992 rfl
  have hBridge5 : (rup q11EdgeS002G011082P01AtanRatio) = N3.frac (87240848408) 1099511627776 := root129_rup_cert (87240848408 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P01AtanUp = N3.frac (10905106051) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87240848408 : Int) * 137438953472 = (10905106051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082P01AtanRatio) = q11EdgeS002G011082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082P01AtanH0 : Rat := ((8928789690068874056977125339502196520111833101277117333032099061729570326912612059227334770242211915739569669504800918222933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G011082P01AtanH1 : Rat := ((2457787672385528396471120791875166348463259985814401631513607462326084907246733425921436511158594043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G011082P01AtanH2 : Rat := ((1218945736085306088817746711447759263751007915578483170722131468381732268213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G011082P01AtanH3 : Rat := ((143983827333553282862882565645723950624480610571039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G011082P01AtanH4 : Rat := ((13229685325083962531829095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G011082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P01AtanP1 : Rat := ((7610965630773154437649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082P01AtanP2 : Rat := ((57926797832810200603854801792196341428647201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082P01AtanP3 : Rat := ((440878867406263283912577824520092996326472863920562557947972870449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082P01AtanP4 : Rat := ((3355513907163264553390379271616464175839281530303046228723065891057771607921504925134401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082P01AtanP5 : Rat := ((25538701021000947782367689207544897206552501718111062295278017144586056292636354228367278795763701650899463249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082P01AtanP6 : Rat := ((194374175725429481795203132502918653707961082814710854116010164469426897554034727198428448164272189627341160046974919293316537461601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082P01AtanH6_exact : hsum (-q11EdgeS002G011082P01AtanDown ^ 2) 6 0 = q11EdgeS002G011082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge8 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (-7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082P01AtanH5_exact : hsum (-q11EdgeS002G011082P01AtanDown ^ 2) 5 1 = q11EdgeS002G011082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge8 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (-7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7610965630773154437649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH6)) = q11EdgeS002G011082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P01AtanDown ^ 2) 5 0 q11EdgeS002G011082P01AtanH6 q11EdgeS002G011082P01AtanH5 q11EdgeS002G011082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_987ca273d371d141 : q11EdgeS002G011082P01AtanH4 = N3.frac (13229685325083962531829095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanH4_exact : hsum (-q11EdgeS002G011082P01AtanDown ^ 2) 4 2 = q11EdgeS002G011082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge8 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (-7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P01AtanH4 = N3.frac (13229685325083962531829095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_987ca273d371d141
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7610965630773154437649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7610965630773154437649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH5) = N3.frac (-7610965630773154437649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7610965630773154437649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229685325083962531829095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH5)) = N3.frac (13229685325083962531829095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229685325083962531829095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229685325083962531829095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH5)) = q11EdgeS002G011082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P01AtanDown ^ 2) 4 1 q11EdgeS002G011082P01AtanH5 q11EdgeS002G011082P01AtanH4 q11EdgeS002G011082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4971bb459772c40c : q11EdgeS002G011082P01AtanH3 = N3.frac (143983827333553282862882565645723950624480610571039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanH3_exact : hsum (-q11EdgeS002G011082P01AtanDown ^ 2) 3 3 = q11EdgeS002G011082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge8 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (-7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P01AtanH3 = N3.frac (143983827333553282862882565645723950624480610571039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4971bb459772c40c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P01AtanH4 = N3.frac (13229685325083962531829095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_987ca273d371d141
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7610965630773154437649 : Int) * (13229685325083962531829095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-100690680315158005611747541884009760208101597655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH4) = N3.frac (-100690680315158005611747541884009760208101597655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-100690680315158005611747541884009760208101597655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143983827333553282862882565645723950624480610571039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH4)) = N3.frac (143983827333553282862882565645723950624480610571039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143983827333553282862882565645723950624480610571039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143983827333553282862882565645723950624480610571039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH4)) = q11EdgeS002G011082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P01AtanDown ^ 2) 3 2 q11EdgeS002G011082P01AtanH4 q11EdgeS002G011082P01AtanH3 q11EdgeS002G011082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26de8a809dca5bf1 : q11EdgeS002G011082P01AtanH2 = N3.frac (1218945736085306088817746711447759263751007915578483170722131468381732268213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanH2_exact : hsum (-q11EdgeS002G011082P01AtanDown ^ 2) 2 4 = q11EdgeS002G011082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge8 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (-7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P01AtanH2 = N3.frac (1218945736085306088817746711447759263751007915578483170722131468381732268213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26de8a809dca5bf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P01AtanH3 = N3.frac (143983827333553282862882565645723950624480610571039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4971bb459772c40c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7610965630773154437649 : Int) * (143983827333553282862882565645723950624480610571039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1095855961222850316695691313416653543487684991264153451228325822810647311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH3) = N3.frac (-1095855961222850316695691313416653543487684991264153451228325822810647311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1095855961222850316695691313416653543487684991264153451228325822810647311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218945736085306088817746711447759263751007915578483170722131468381732268213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH3)) = N3.frac (1218945736085306088817746711447759263751007915578483170722131468381732268213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218945736085306088817746711447759263751007915578483170722131468381732268213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218945736085306088817746711447759263751007915578483170722131468381732268213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH3)) = q11EdgeS002G011082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P01AtanDown ^ 2) 2 3 q11EdgeS002G011082P01AtanH3 q11EdgeS002G011082P01AtanH2 q11EdgeS002G011082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c8db63c4e1a8d8e : q11EdgeS002G011082P01AtanH1 = N3.frac (2457787672385528396471120791875166348463259985814401631513607462326084907246733425921436511158594043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanH1_exact : hsum (-q11EdgeS002G011082P01AtanDown ^ 2) 1 5 = q11EdgeS002G011082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge8 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (-7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P01AtanH1 = N3.frac (2457787672385528396471120791875166348463259985814401631513607462326084907246733425921436511158594043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c8db63c4e1a8d8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P01AtanH2 = N3.frac (1218945736085306088817746711447759263751007915578483170722131468381732268213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26de8a809dca5bf1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7610965630773154437649 : Int) * (1218945736085306088817746711447759263751007915578483170722131468381732268213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9277354103122748695129278750666343902863737507532317775225594708578876029906409355084699253151237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH2) = N3.frac (-9277354103122748695129278750666343902863737507532317775225594708578876029906409355084699253151237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9277354103122748695129278750666343902863737507532317775225594708578876029906409355084699253151237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457787672385528396471120791875166348463259985814401631513607462326084907246733425921436511158594043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH2)) = N3.frac (2457787672385528396471120791875166348463259985814401631513607462326084907246733425921436511158594043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457787672385528396471120791875166348463259985814401631513607462326084907246733425921436511158594043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457787672385528396471120791875166348463259985814401631513607462326084907246733425921436511158594043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH2)) = q11EdgeS002G011082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P01AtanDown ^ 2) 1 4 q11EdgeS002G011082P01AtanH2 q11EdgeS002G011082P01AtanH1 q11EdgeS002G011082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_72ab6acd9cc00a4d : q11EdgeS002G011082P01AtanH0 = N3.frac (8928789690068874056977125339502196520111833101277117333032099061729570326912612059227334770242211915739569669504800918222933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanH0_exact : hsum (-q11EdgeS002G011082P01AtanDown ^ 2) 0 6 = q11EdgeS002G011082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge8 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (-7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P01AtanH0 = N3.frac (8928789690068874056977125339502196520111833101277117333032099061729570326912612059227334770242211915739569669504800918222933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72ab6acd9cc00a4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P01AtanH1 = N3.frac (2457787672385528396471120791875166348463259985814401631513607462326084907246733425921436511158594043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c8db63c4e1a8d8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7610965630773154437649 : Int) * (2457787672385528396471120791875166348463259985814401631513607462326084907246733425921436511158594043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18706137502264206180634591488239624440597470876142138926135608683773683375742680164386378873465670185834821380769146324907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH1) = N3.frac (-18706137502264206180634591488239624440597470876142138926135608683773683375742680164386378873465670185834821380769146324907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18706137502264206180634591488239624440597470876142138926135608683773683375742680164386378873465670185834821380769146324907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928789690068874056977125339502196520111833101277117333032099061729570326912612059227334770242211915739569669504800918222933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH1)) = N3.frac (8928789690068874056977125339502196520111833101277117333032099061729570326912612059227334770242211915739569669504800918222933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928789690068874056977125339502196520111833101277117333032099061729570326912612059227334770242211915739569669504800918222933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928789690068874056977125339502196520111833101277117333032099061729570326912612059227334770242211915739569669504800918222933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P01AtanDown ^ 2)) * q11EdgeS002G011082P01AtanH1)) = q11EdgeS002G011082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P01AtanDown ^ 2) 0 5 q11EdgeS002G011082P01AtanH1 q11EdgeS002G011082P01AtanH0 q11EdgeS002G011082P01AtanH1_exact hBridge33
theorem q11EdgeS002G011082P01AtanP0_exact : (q11EdgeS002G011082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_66ff9757aa3939ba : q11EdgeS002G011082P01AtanP1 = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanP1_exact : (q11EdgeS002G011082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G011082P01AtanP1 = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66ff9757aa3939ba
  have hBridge2 : q11EdgeS002G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge10 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7610965630773154437649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P01AtanP0 * (q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7610965630773154437649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7610965630773154437649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P01AtanP0 * (q11EdgeS002G011082P01AtanDown ^ 2)) = q11EdgeS002G011082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01AtanDown ^ 2) 0 q11EdgeS002G011082P01AtanP0 q11EdgeS002G011082P01AtanP1 q11EdgeS002G011082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_13aeea762b34925e : q11EdgeS002G011082P01AtanP2 = N3.frac (57926797832810200603854801792196341428647201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanP2_exact : (q11EdgeS002G011082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G011082P01AtanP2 = N3.frac (57926797832810200603854801792196341428647201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13aeea762b34925e
  have hBridge2 : q11EdgeS002G011082P01AtanP1 = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66ff9757aa3939ba
  have hBridge3 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge10 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7610965630773154437649 : Int) * (7610965630773154437649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (57926797832810200603854801792196341428647201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P01AtanP1 * (q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (57926797832810200603854801792196341428647201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57926797832810200603854801792196341428647201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (57926797832810200603854801792196341428647201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P01AtanP1 * (q11EdgeS002G011082P01AtanDown ^ 2)) = q11EdgeS002G011082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01AtanDown ^ 2) 1 q11EdgeS002G011082P01AtanP1 q11EdgeS002G011082P01AtanP2 q11EdgeS002G011082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ec1f438c1e60eee1 : q11EdgeS002G011082P01AtanP3 = N3.frac (440878867406263283912577824520092996326472863920562557947972870449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanP3_exact : (q11EdgeS002G011082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G011082P01AtanP3 = N3.frac (440878867406263283912577824520092996326472863920562557947972870449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec1f438c1e60eee1
  have hBridge2 : q11EdgeS002G011082P01AtanP2 = N3.frac (57926797832810200603854801792196341428647201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13aeea762b34925e
  have hBridge3 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge10 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57926797832810200603854801792196341428647201 : Int) * (7610965630773154437649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (440878867406263283912577824520092996326472863920562557947972870449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P01AtanP2 * (q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (440878867406263283912577824520092996326472863920562557947972870449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (440878867406263283912577824520092996326472863920562557947972870449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (440878867406263283912577824520092996326472863920562557947972870449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P01AtanP2 * (q11EdgeS002G011082P01AtanDown ^ 2)) = q11EdgeS002G011082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01AtanDown ^ 2) 2 q11EdgeS002G011082P01AtanP2 q11EdgeS002G011082P01AtanP3 q11EdgeS002G011082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc2de68f9dcb1f3a : q11EdgeS002G011082P01AtanP4 = N3.frac (3355513907163264553390379271616464175839281530303046228723065891057771607921504925134401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanP4_exact : (q11EdgeS002G011082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G011082P01AtanP4 = N3.frac (3355513907163264553390379271616464175839281530303046228723065891057771607921504925134401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc2de68f9dcb1f3a
  have hBridge2 : q11EdgeS002G011082P01AtanP3 = N3.frac (440878867406263283912577824520092996326472863920562557947972870449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec1f438c1e60eee1
  have hBridge3 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge10 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (440878867406263283912577824520092996326472863920562557947972870449 : Int) * (7610965630773154437649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3355513907163264553390379271616464175839281530303046228723065891057771607921504925134401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P01AtanP3 * (q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (3355513907163264553390379271616464175839281530303046228723065891057771607921504925134401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3355513907163264553390379271616464175839281530303046228723065891057771607921504925134401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3355513907163264553390379271616464175839281530303046228723065891057771607921504925134401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P01AtanP3 * (q11EdgeS002G011082P01AtanDown ^ 2)) = q11EdgeS002G011082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01AtanDown ^ 2) 3 q11EdgeS002G011082P01AtanP3 q11EdgeS002G011082P01AtanP4 q11EdgeS002G011082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_affe7985023fbcbb : q11EdgeS002G011082P01AtanP5 = N3.frac (25538701021000947782367689207544897206552501718111062295278017144586056292636354228367278795763701650899463249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanP5_exact : (q11EdgeS002G011082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G011082P01AtanP5 = N3.frac (25538701021000947782367689207544897206552501718111062295278017144586056292636354228367278795763701650899463249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_affe7985023fbcbb
  have hBridge2 : q11EdgeS002G011082P01AtanP4 = N3.frac (3355513907163264553390379271616464175839281530303046228723065891057771607921504925134401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc2de68f9dcb1f3a
  have hBridge3 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge10 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3355513907163264553390379271616464175839281530303046228723065891057771607921504925134401 : Int) * (7610965630773154437649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25538701021000947782367689207544897206552501718111062295278017144586056292636354228367278795763701650899463249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P01AtanP4 * (q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (25538701021000947782367689207544897206552501718111062295278017144586056292636354228367278795763701650899463249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25538701021000947782367689207544897206552501718111062295278017144586056292636354228367278795763701650899463249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25538701021000947782367689207544897206552501718111062295278017144586056292636354228367278795763701650899463249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P01AtanP4 * (q11EdgeS002G011082P01AtanDown ^ 2)) = q11EdgeS002G011082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01AtanDown ^ 2) 4 q11EdgeS002G011082P01AtanP4 q11EdgeS002G011082P01AtanP5 q11EdgeS002G011082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2e2e3a6116470641 : q11EdgeS002G011082P01AtanP6 = N3.frac (194374175725429481795203132502918653707961082814710854116010164469426897554034727198428448164272189627341160046974919293316537461601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanP6_exact : (q11EdgeS002G011082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G011082P01AtanP6 = N3.frac (194374175725429481795203132502918653707961082814710854116010164469426897554034727198428448164272189627341160046974919293316537461601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2e2e3a6116470641
  have hBridge2 : q11EdgeS002G011082P01AtanP5 = N3.frac (25538701021000947782367689207544897206552501718111062295278017144586056292636354228367278795763701650899463249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_affe7985023fbcbb
  have hBridge3 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87240848407 : Int) * (87240848407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7610965630773154437649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P01AtanDown ^ 2) = (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanDown) := pow_two q11EdgeS002G011082P01AtanDown
  have hBridge10 : (q11EdgeS002G011082P01AtanDown ^ 2) = N3.frac (7610965630773154437649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25538701021000947782367689207544897206552501718111062295278017144586056292636354228367278795763701650899463249 : Int) * (7610965630773154437649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (194374175725429481795203132502918653707961082814710854116010164469426897554034727198428448164272189627341160046974919293316537461601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P01AtanP5 * (q11EdgeS002G011082P01AtanDown ^ 2)) = N3.frac (194374175725429481795203132502918653707961082814710854116010164469426897554034727198428448164272189627341160046974919293316537461601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194374175725429481795203132502918653707961082814710854116010164469426897554034727198428448164272189627341160046974919293316537461601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (194374175725429481795203132502918653707961082814710854116010164469426897554034727198428448164272189627341160046974919293316537461601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P01AtanP5 * (q11EdgeS002G011082P01AtanDown ^ 2)) = q11EdgeS002G011082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P01AtanDown ^ 2) 5 q11EdgeS002G011082P01AtanP5 q11EdgeS002G011082P01AtanP6 q11EdgeS002G011082P01AtanP5_exact hBridge19
def q11EdgeS002G011082P01AtanSeries : QI := ⟨((12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Rat) / (45045 * 2 ^ 520)), ((12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G011082P01AtanShifted : QI := ⟨((12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Rat) / (45045 * 2 ^ 520)), ((12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G011082P01AtanPositive : QI := ⟨((4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G011082P01AtanValue : QI := ⟨((820025184195 : Rat) / 549755813888), ((205006296049 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f50ded9f71229a4a : q11EdgeS002G011082P01AtanSeries.lo = N3.frac (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15ad8b4b62d79052 : q11EdgeS002G011082P01AtanSeries.hi = N3.frac (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanSeries_exact : atser q11EdgeS002G011082P01AtanRatio = q11EdgeS002G011082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082P01AtanRatio q11EdgeS002G011082P01AtanDown q11EdgeS002G011082P01AtanUp q11EdgeS002G011082P01AtanH0 q11EdgeS002G011082P01AtanP6 q11EdgeS002G011082P01AtanSeries
    q11EdgeS002G011082P01AtanDown_exact q11EdgeS002G011082P01AtanUp_exact q11EdgeS002G011082P01AtanH0_exact q11EdgeS002G011082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P01AtanDown = N3.frac (87240848407) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P01AtanUp = N3.frac (10905106051) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G011082P01AtanH0 = N3.frac (8928789690068874056977125339502196520111833101277117333032099061729570326912612059227334770242211915739569669504800918222933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72ab6acd9cc00a4d
  have hBridge7 : q11EdgeS002G011082P01AtanP6 = N3.frac (194374175725429481795203132502918653707961082814710854116010164469426897554034727198428448164272189627341160046974919293316537461601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2e2e3a6116470641
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87240848407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87240848407 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (87240848407 : Int) * (8928789690068874056977125339502196520111833101277117333032099061729570326912612059227334770242211915739569669504800918222933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (778955187809283154993916472410149535454599358275401671349005487909356380119428620995452018241340984413404854828683427665401301683917731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanH0) = N3.frac (778955187809283154993916472410149535454599358275401671349005487909356380119428620995452018241340984413404854828683427665401301683917731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87240848407 : Int) * (194374175725429481795203132502918653707961082814710854116010164469426897554034727198428448164272189627341160046974919293316537461601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16957367998697772676263882702458660753188761274893762493472334750148409555679862726731696054935527528764827966129663932999287612953669424519607 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanP6) = N3.frac (16957367998697772676263882702458660753188761274893762493472334750148409555679862726731696054935527528764827966129663932999287612953669424519607) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16957367998697772676263882702458660753188761274893762493472334750148409555679862726731696054935527528764827966129663932999287612953669424519607 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16957367998697772676263882702458660753188761274893762493472334750148409555679862726731696054935527528764827966129663932999287612953669424519607 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanP6) / (13 : Rat)) = N3.frac (16957367998697772676263882702458660753188761274893762493472334750148409555679862726731696054935527528764827966129663932999287612953669424519607) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((778955187809283154993916472410149535454599358275401671349005487909356380119428620995452018241340984413404854828683427665401301683917731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16957367998697772676263882702458660753188761274893762493472334750148409555679862726731696054935527528764827966129663932999287612953669424519607 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanH0) - ((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanP6) / (13 : Rat))) = N3.frac (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((778955187809283154993916472410149535454599358275401671349005487909356380119428620995452018241340984413404854828683427665401301683917731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16957367998697772676263882702458660753188761274893762493472334750148409555679862726731696054935527528764827966129663932999287612953669424519607 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12242087505250324253493215275622356928563101325196547302772221885585446128906481565861744089184304934099077097100752446377329999530851111961132559648100221324783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanH0) + ((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanP6) / (13 : Rat))) = N3.frac (12242087505250324253493215275622356928563101325196547302772221885585446128906481565861744089184304934099077097100752446377329999530851111961132559648100221324783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10905106051 : Int) * 1099511627776 - (87240848407 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G011082P01AtanUp - q11EdgeS002G011082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12242087505250324253493215275622356928563101325196547302772221885585446128906481565861744089184304934099077097100752446377329999530851111961132559648100221324783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanH0) + ((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P01AtanUp - q11EdgeS002G011082P01AtanDown)) = N3.frac (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082P01AtanSeries.lo = N3.frac (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f50ded9f71229a4a
  have hBridge52 : q11EdgeS002G011082P01AtanSeries.hi = N3.frac (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15ad8b4b62d79052
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanH0) - ((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanP6) / (13 : Rat))) = q11EdgeS002G011082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanH0) + ((q11EdgeS002G011082P01AtanDown * q11EdgeS002G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P01AtanUp - q11EdgeS002G011082P01AtanDown)) = q11EdgeS002G011082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b9a6e0a7a7d1174b : q11EdgeS002G011082P01AtanShifted.lo = N3.frac (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5dcb7220000ae4f : q11EdgeS002G011082P01AtanShifted.hi = N3.frac (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanShifted_exact : atanS q11EdgeS002G011082P01AtanReduced = q11EdgeS002G011082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082P01AtanReduced q11EdgeS002G011082P01AtanRatio q11EdgeS002G011082P01AtanIndex q11EdgeS002G011082P01AtanSeries q11EdgeS002G011082P01AtanShifted
    q11EdgeS002G011082P01AtanIndex_exact q11EdgeS002G011082P01AtanRatio_exact q11EdgeS002G011082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P01AtanSeries.lo = N3.frac (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f50ded9f71229a4a
  have hBridge5 : q11EdgeS002G011082P01AtanSeries.hi = N3.frac (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15ad8b4b62d79052
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082P01AtanSeries.lo) = N3.frac (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082P01AtanSeries.hi) = N3.frac (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082P01AtanShifted.lo = N3.frac (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9a6e0a7a7d1174b
  have hBridge17 : q11EdgeS002G011082P01AtanShifted.hi = N3.frac (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5dcb7220000ae4f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082P01AtanSeries.lo) = q11EdgeS002G011082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082P01AtanSeries.hi) = q11EdgeS002G011082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2313f658d8c72569 : q11EdgeS002G011082P01AtanPositive.lo = N3.frac (4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf6f0d6759f49bad : q11EdgeS002G011082P01AtanPositive.hi = N3.frac (4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P01AtanPositive_exact : atanP q11EdgeS002G011082P01AtanMagnitude = q11EdgeS002G011082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082P01AtanMagnitude q11EdgeS002G011082P01AtanReduced q11EdgeS002G011082P01AtanShifted q11EdgeS002G011082P01AtanPositive
    q11EdgeS002G011082P01AtanReduced_exact q11EdgeS002G011082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P01AtanMagnitude = N3.frac (11321455238888640049) (898301878125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (898301878125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898301878124999999 rfl
  have hInt7 : (1 : Int) * 898301878125000000 < (11321455238888640049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10423153360763640048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082P01AtanShifted.lo = N3.frac (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9a6e0a7a7d1174b
  have hBridge24 : q11EdgeS002G011082P01AtanShifted.hi = N3.frac (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5dcb7220000ae4f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12242087505390943416942199145684940975779134501438992906108565511075896854152806435836880431542624122511572092941646850489693760859176566025606100459722062302703 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P01AtanShifted.hi) = N3.frac (4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12242087505250206738932984300057710419855973286677527704656586871811366365626663037383523227735608683445416393894978106119524720959795426897974790718988300448273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P01AtanShifted.lo) = N3.frac (4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082P01AtanPositive.lo = N3.frac (4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2313f658d8c72569
  have hBridge46 : q11EdgeS002G011082P01AtanPositive.hi = N3.frac (4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf6f0d6759f49bad
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P01AtanShifted.hi) = q11EdgeS002G011082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P01AtanShifted.lo) = q11EdgeS002G011082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082P01AtanValue_exact : atanI q11EdgeS002G011082P01AtanArgument = q11EdgeS002G011082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082P01AtanArgument q11EdgeS002G011082P01AtanMagnitude q11EdgeS002G011082P01AtanPositive q11EdgeS002G011082P01AtanValue
    q11EdgeS002G011082P01AtanMagnitude_exact q11EdgeS002G011082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P01AtanArgument = N3.frac (11321455238888640049) (898301878125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (898301878125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898301878124999999 rfl
  have hInt7 : (0 : Int) * 898301878125000000 ≤ (11321455238888640049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11321455238888640049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P01AtanPositive.lo = N3.frac (4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2313f658d8c72569
  have hBridge10 : q11EdgeS002G011082P01AtanPositive.hi = N3.frac (4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf6f0d6759f49bad
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1640050368390 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 658040247965133185190722264231359865572174201606279660085994065384174303980586448825026385238640777481598901621665975469561478167374507961284421494724245440112748749737951232 rfl
  have hInt13 : (4398775307030315339498351218674486914595665644103543192244125879262061408930034079838186940586298879093425069847747825865808703182980801595885970069937884796128948820696780557 : Int) * 1099511627776 < ((1640050368390 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2290957350688501025504160333640624210659798617673917408759503128133632633200384857669311640937766277695634912108852892502642348254813642640459249010544592959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G011082P01AtanPositive.lo) = N3.frac (1640050368390) 1099511627776 := root129_rdn_cert (1640050368390 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1640050368392 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 660504723127594043880080299609126234231768310503122199662170081644036951796182714821362469228594304419540686650489524686983096249082229771112910754182325945878453218101428223 rfl
  have hInt17 : (4398775307032999678616970696368591850097747715760686186078273006833203957852412189097809308169523823803885874721799049533765051998249399718546353477804398094273737424687968499 : Int) * 1099511627776 ≤ (1640050368392 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2288492875526040166814802298262857842000204508777074869183327111873769985384788591672975556947812750757693127080029343285220730173105920830630759751086512454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G011082P01AtanPositive.hi) = N3.frac (1640050368392) 1099511627776 := root129_rup_cert (1640050368392 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082P01AtanValue.lo = N3.frac (820025184195) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G011082P01AtanValue.hi = N3.frac (205006296049) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640050368390 : Int) * 549755813888 = (820025184195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082P01AtanPositive.lo) = q11EdgeS002G011082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640050368392 : Int) * 137438953472 = (205006296049 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082P01AtanPositive.hi) = q11EdgeS002G011082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082P01 : EV := ⟨⟨((-195326932195 : Rat) / 549755813888), ((-195326932193 : Rat) / 549755813888)⟩, ⟨((775876501743 : Rat) / 1099511627776), ((48492281359 : Rat) / 68719476736)⟩, ⟨((820025184195 : Rat) / 549755813888), ((205006296049 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G011082P01AtU_exact : edge q11EdgeS002G011082P01U q11EdgeS002G011082Y = q11EdgeS002G011082P01 := by
  refine q11Edge082_exact q11EdgeS002G011082P01U q11EdgeS002G011082Y q11EdgeS002G011082P01LogArgument q11EdgeS002G011082P01AtanArgument q11EdgeS002G011082P01LogValue q11EdgeS002G011082P01AtanValue q11EdgeS002G011082P01
    q11EdgeS002G011082P01LogArgument_exact q11EdgeS002G011082P01AtanArgument_exact q11EdgeS002G011082P01LogValue_exact q11EdgeS002G011082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P01U = N3.frac (79250186672220480343) (39255523282139222500) := rfl
  have hBridge5 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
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
  have hInt17 : 0 < (39255523282139222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39255523282139222499 rfl
  have hInt18 : (0 : Int) * 39255523282139222500 ≤ (79250186672220480343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79250186672220480343 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082P01LogValue.lo = N3.frac (775876501743) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G011082P01LogValue.hi = N3.frac (48492281359) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (775876501743 : Int) * (1099511627776 : Int) = (775876501743 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.lo) = N3.frac (775876501743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (48492281359 : Int) * (68719476736 : Int) = (48492281359 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.hi) = N3.frac (48492281359) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082P01AtanValue.lo = N3.frac (820025184195) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G011082P01AtanValue.hi = N3.frac (205006296049) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((775876501743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-323635126033 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.lo) - (1 : Rat)) = N3.frac (-323635126033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43161904303143562638430044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79250186672220480343 : Int) * (-323635126033 : Int) * (43161904303143562638430044160000 : Int) = (-25648144151802852015770604069319 : Int) * 39255523282139222500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.lo) - (1 : Rat))) = N3.frac (-25648144151802852015770604069319) (43161904303143562638430044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (820025184195 : Int) * (539523803789294532980375552 : Int) = (128910278537629324091015625 : Int) * 15702209312855689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082P01AtanValue.lo) = N3.frac (128910278537629324091015625) (539523803789294532980375552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43161904303143562638430044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43161904303143562638430044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25648144151802852015770604069319 : Int) * 539523803789294532980375552 + (128910278537629324091015625 : Int) * 43161904303143562638430044160000) * (43161904303143562638430044160000 : Int) = (-15335321868792506088489354069319 : Int) * 43161904303143562638430044160000 * 539523803789294532980375552 := rfl
  have hBridge57 : ((q11EdgeS002G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P01AtanValue.lo)) = N3.frac (-15335321868792506088489354069319) (43161904303143562638430044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((48492281359 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-20227195377 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.hi) - (1 : Rat)) = N3.frac (-20227195377) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2697619018946472664901877760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79250186672220480343 : Int) * (-20227195377 : Int) * (2697619018946472664901877760000 : Int) = (-1603009009482725114318648974311 : Int) * 39255523282139222500 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS002G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1603009009482725114318648974311) (2697619018946472664901877760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (205006296049 : Int) * (134880950947323633245093888 : Int) = (32227569634446631729921875 : Int) * 15702209312855689 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082P01AtanValue.hi) = N3.frac (32227569634446631729921875) (134880950947323633245093888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2697619018946472664901877760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2697619018946472664901877760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1603009009482725114318648974311 : Int) * 134880950947323633245093888 + (32227569634446631729921875 : Int) * 2697619018946472664901877760000) * (2697619018946472664901877760000 : Int) = (-958457616793792479720211474311 : Int) * 2697619018946472664901877760000 * 134880950947323633245093888 := rfl
  have hBridge77 : ((q11EdgeS002G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P01AtanValue.hi)) = N3.frac (-958457616793792479720211474311) (2697619018946472664901877760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43161904303143562638430044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-390653864390 : Int) * 43161904303143562638430044160000 ≤ (-15335321868792506088489354069319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29464104709400684178608232595456 rfl
  have hInt80 : (-15335321868792506088489354069319 : Int) * 1099511627776 < ((-390653864390 : Int)+1) * 43161904303143562638430044160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13697799593742878459821811564543 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P01AtanValue.lo))) = N3.frac (-390653864390) 1099511627776 := root129_rdn_cert (-390653864390 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2697619018946472664901877760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-390653864386 : Int)-1) * 2697619018946472664901877760000 < (-958457616793792479720211474311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58912537063461950050915057663 rfl
  have hInt84 : (-958457616793792479720211474311 : Int) * 1099511627776 ≤ (-390653864386 : Int) * 2697619018946472664901877760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2638706481883010714850962702336 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P01AtanValue.hi))) = N3.frac (-390653864386) 1099511627776 := root129_rup_cert (-390653864386 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082P01.g.lo = N3.frac (-195326932195) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-390653864390 : Int) * 549755813888 = (-195326932195 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P01AtanValue.lo))) = q11EdgeS002G011082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082P01.g.hi = N3.frac (-195326932193) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-390653864386 : Int) * 549755813888 = (-195326932193 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P01AtanValue.hi))) = q11EdgeS002G011082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082P01.l.lo = N3.frac (775876501743) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775876501743 : Int) * 1099511627776 = (775876501743 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.lo) = q11EdgeS002G011082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082P01.l.hi = N3.frac (48492281359) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (48492281359 : Int) * 68719476736 = (48492281359 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P01LogValue.hi) = q11EdgeS002G011082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082P01.a.lo = N3.frac (820025184195) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820025184195 : Int) * 549755813888 = (820025184195 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G011082P01AtanValue.lo = q11EdgeS002G011082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082P01.a.hi = N3.frac (205006296049) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205006296049 : Int) * 137438953472 = (205006296049 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G011082P01AtanValue.hi = q11EdgeS002G011082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082P01_exact : edge (q11EdgeS002G011082X - pinnedEdge 1) q11EdgeS002G011082Y = q11EdgeS002G011082P01 := by
  rw [q11EdgeS002G011082P01U_exact]
  exact q11EdgeS002G011082P01AtU_exact

end Li2Lean.P0.Q11Data
end
