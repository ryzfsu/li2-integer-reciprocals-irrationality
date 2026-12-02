/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082P00U : Rat := ((10781752486589404609239 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082P00LogArgument : Rat := ((116262403387180548657194791429700178284159121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082P00AtanArgument : Rat := ((3593917495529801536413 : Rat) / 42448275850000000000)
theorem q11EdgeS000G014082P00U_exact : q11EdgeS000G014082X - pinnedEdge 0 = q11EdgeS000G014082P00U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 32 - (8 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (10781752486589404609239 : Int) * 5000618474289343805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G014082X - pinnedEdge 0) = N3.frac (10781752486589404609239) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082P00U = N3.frac (10781752486589404609239) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781752486589404609239 : Int) * 5000618474289343805000 = (10781752486589404609239 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X - pinnedEdge 0) = q11EdgeS000G014082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082P00LogArgument_exact : q11EdgeS000G014082P00U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082P00LogArgument := by
  have hBridge1 : q11EdgeS000G014082P00U = N3.frac (10781752486589404609239) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781752486589404609239 : Int) * (10781752486589404609239 : Int) * (25006185125403884629324626977491878025000000 : Int) = (116246186682076809418192291429700178284159121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082P00U * q11EdgeS000G014082P00U) = N3.frac (116246186682076809418192291429700178284159121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00U ^ 2) = (q11EdgeS000G014082P00U * q11EdgeS000G014082P00U) := pow_two q11EdgeS000G014082P00U
  have hBridge8 : (q11EdgeS000G014082P00U ^ 2) = N3.frac (116246186682076809418192291429700178284159121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116246186682076809418192291429700178284159121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (116262403387180548657194791429700178284159121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082P00U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (116262403387180548657194791429700178284159121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082P00LogArgument = N3.frac (116262403387180548657194791429700178284159121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116262403387180548657194791429700178284159121 : Int) * 25006185125403884629324626977491878025000000 = (116262403387180548657194791429700178284159121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082P00U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082P00AtanArgument_exact : q11EdgeS000G014082P00U / q11EdgeS000G014082Y = q11EdgeS000G014082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G014082P00U = N3.frac (10781752486589404609239) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781752486589404609239 : Int) * 1000123694857868761 * (42448275850000000000 : Int) = (3593917495529801536413 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082P00U / q11EdgeS000G014082Y) = N3.frac (3593917495529801536413) (42448275850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082P00AtanArgument = N3.frac (3593917495529801536413) (42448275850000000000) := rfl
  have hInt10 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3593917495529801536413 : Int) * 42448275850000000000 = (3593917495529801536413 : Int) * 42448275850000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082P00U / q11EdgeS000G014082Y) = q11EdgeS000G014082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082P00LogK : Int := 2
def q11EdgeS000G014082P00LogDown : Rat := ((639001229877 : Rat) / 549755813888)
def q11EdgeS000G014082P00LogUp : Rat := ((1278002459755 : Rat) / 1099511627776)
def q11EdgeS000G014082P00LogY : Rat := ((89245415989 : Rat) / 1188757043765)
theorem q11EdgeS000G014082P00LogK_exact : logRed q11EdgeS000G014082P00LogArgument = q11EdgeS000G014082P00LogK := by
  have hBridge1 : q11EdgeS000G014082P00LogArgument = N3.frac (116262403387180548657194791429700178284159121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3304230250277021970633011760235299175647281 : Int) * 116262403387180548657194791429700178284159121 + (-15362509247824621542646961655004899285696479 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082P00LogArgument.num = (116262403387180548657194791429700178284159121 : Int) ∧ q11EdgeS000G014082P00LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (3304230250277021970633011760235299175647281) (-15362509247824621542646961655004899285696479) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116262403387180548657194791429700178284159121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116262403387180548657194791429700178284159121 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116262403387180548657194791429700178284159121 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100024740501615538517298507909967512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116262403387180548657194791429700178284159121 : Int) * 1 * (100024740501615538517298507909967512100000000 : Int) = (116262403387180548657194791429700178284159121 : Int) * 25006185125403884629324626977491878025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082P00LogArgument / pow2z (2 : Int)) = N3.frac (116262403387180548657194791429700178284159121) (100024740501615538517298507909967512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100024740501615538517298507909967512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100024740501615538517298507909967512099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116262403387180548657194791429700178284159121 : Int) * 3 ≤ (4 : Int) * 100024740501615538517298507909967512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51311751844920508097609657350769513547522637 rfl
  have hBridge42 : (q11EdgeS000G014082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100024740501615538517298507909967512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100024740501615538517298507909967512099999999 rfl
  have hInt45 : (2 : Int) * 100024740501615538517298507909967512100000000 ≤ (116262403387180548657194791429700178284159121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148737729158310568936987358469165510652477363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G014082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G014082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116262403387180548657194791429700178284159121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G014082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G014082P00LogDown_exact : rdn (q11EdgeS000G014082P00LogArgument / pow2z q11EdgeS000G014082P00LogK) = q11EdgeS000G014082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P00LogArgument = N3.frac (116262403387180548657194791429700178284159121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100024740501615538517298507909967512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116262403387180548657194791429700178284159121 : Int) * 1 * (100024740501615538517298507909967512100000000 : Int) = (116262403387180548657194791429700178284159121 : Int) * 25006185125403884629324626977491878025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P00LogArgument / pow2z q11EdgeS000G014082P00LogK) = N3.frac (116262403387180548657194791429700178284159121) (100024740501615538517298507909967512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100024740501615538517298507909967512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278002459754 : Int) * 100024740501615538517298507909967512100000000 ≤ (116262403387180548657194791429700178284159121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68614989342192950765951258825443782707344896 rfl
  have hInt18 : (116262403387180548657194791429700178284159121 : Int) * 1099511627776 < ((1278002459754 : Int)+1) * 100024740501615538517298507909967512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31409751159422587751347249084523729392655103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082P00LogArgument / pow2z q11EdgeS000G014082P00LogK)) = N3.frac (1278002459754) 1099511627776 := root129_rdn_cert (1278002459754 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P00LogDown = N3.frac (639001229877) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278002459754 : Int) * 549755813888 = (639001229877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082P00LogArgument / pow2z q11EdgeS000G014082P00LogK)) = q11EdgeS000G014082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P00LogUp_exact : rup (q11EdgeS000G014082P00LogArgument / pow2z q11EdgeS000G014082P00LogK) = q11EdgeS000G014082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P00LogArgument = N3.frac (116262403387180548657194791429700178284159121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100024740501615538517298507909967512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116262403387180548657194791429700178284159121 : Int) * 1 * (100024740501615538517298507909967512100000000 : Int) = (116262403387180548657194791429700178284159121 : Int) * 25006185125403884629324626977491878025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P00LogArgument / pow2z q11EdgeS000G014082P00LogK) = N3.frac (116262403387180548657194791429700178284159121) (100024740501615538517298507909967512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100024740501615538517298507909967512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278002459755 : Int)-1) * 100024740501615538517298507909967512100000000 < (116262403387180548657194791429700178284159121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68614989342192950765951258825443782707344895 rfl
  have hInt18 : (116262403387180548657194791429700178284159121 : Int) * 1099511627776 ≤ (1278002459755 : Int) * 100024740501615538517298507909967512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31409751159422587751347249084523729392655104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082P00LogArgument / pow2z q11EdgeS000G014082P00LogK)) = N3.frac (1278002459755) 1099511627776 := root129_rup_cert (1278002459755 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P00LogUp = N3.frac (1278002459755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278002459755 : Int) * 1099511627776 = (1278002459755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082P00LogArgument / pow2z q11EdgeS000G014082P00LogK)) = q11EdgeS000G014082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P00LogY_exact : logCoordinate q11EdgeS000G014082P00LogDown = q11EdgeS000G014082P00LogY := by
  have hBridge1 : q11EdgeS000G014082P00LogDown = N3.frac (639001229877) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((639001229877 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89245415989 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082P00LogDown - (1 : Rat)) = N3.frac (89245415989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((639001229877 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188757043765 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082P00LogDown + (1 : Rat)) = N3.frac (1188757043765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89245415989 : Int) * 549755813888 * (1188757043765 : Int) = (89245415989 : Int) * 549755813888 * (1188757043765 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082P00LogDown - (1 : Rat)) / (q11EdgeS000G014082P00LogDown + (1 : Rat))) = N3.frac (89245415989) (1188757043765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082P00LogDown = ((q11EdgeS000G014082P00LogDown - (1 : Rat)) / (q11EdgeS000G014082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082P00LogDown = N3.frac (89245415989) (1188757043765) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt23 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89245415989 : Int) * 1188757043765 = (89245415989 : Int) * 1188757043765 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082P00LogDown = q11EdgeS000G014082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082P00LogH0 : Rat := ((3912750802944803152415234487041853328816337801004992696897806641725426057308047045036296125536034899196387238225172993948188 : Rat) / 3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125)
def q11EdgeS000G014082P00LogH1 : Rat := ((924333954706940638682889723261694621989553131853112099616505576907677484871143548730957875212121703 : Rat) / 2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125)
def q11EdgeS000G014082P00LogH2 : Rat := ((392712218155663041200756589656820402610147211397007691026284877885268243168 : Rat) / 1955653251265261617671799942563731855976041024997915742845293990882659328125)
def q11EdgeS000G014082P00LogH3 : Rat := ((198571083765380182560706419108577238460410206363583 : Rat) / 1383902990355256930726354954404991324019001353833125)
def q11EdgeS000G014082P00LogH4 : Rat := ((15616259098585370290760564 : Rat) / 139901187600989310412147275)
def q11EdgeS000G014082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P00LogP1 : Rat := ((7964744275049656848121 : Rat) / 1413143309100902125375225)
def q11EdgeS000G014082P00LogP2 : Rat := ((63437151366936283818575024317115312061230641 : Rat) / 1996974012056647807685937885144287624847043800625)
def q11EdgeS000G014082P00LogP3 : Rat := ((505260688175264279824427406174393096155684074151198324392488475561 : Rat) / 2822010463586236100536507853627318695492122691194683611609370838214515625)
def q11EdgeS000G014082P00LogP4 : Rat := ((4024272173551586022597837227452875100459701053919586091635649995912459653099175397270881 : Rat) / 3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625)
def q11EdgeS000G014082P00LogP5 : Rat := ((32052298755536633862775762345019967065743160987965799626240217209147071883506282532439586168608894975712864601 : Rat) / 5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625)
def q11EdgeS000G014082P00LogP6 : Rat := ((255288363015341645242546988681833799033813037404599976636067779812093147449386797367251836596459548757868006570323522976197694264721 : Rat) / 7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625)
theorem q11EdgeS000G014082P00LogH6_exact : hsum (q11EdgeS000G014082P00LogY ^ 2) 6 0 = q11EdgeS000G014082P00LogH6 := by
  have hBridge1 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt2 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge6 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge8 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082P00LogH5_exact : hsum (q11EdgeS000G014082P00LogY ^ 2) 5 1 = q11EdgeS000G014082P00LogH5 := by
  have hBridge1 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt2 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge6 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge8 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7964744275049656848121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1413143309100902125375225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH6)) = q11EdgeS000G014082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 5 0 q11EdgeS000G014082P00LogH6 q11EdgeS000G014082P00LogH5 q11EdgeS000G014082P00LogH6_exact hBridge32
theorem q11EdgeS000G014082P00LogH4_exact : hsum (q11EdgeS000G014082P00LogY ^ 2) 4 2 = q11EdgeS000G014082P00LogH4 := by
  have hBridge1 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt2 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge6 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge8 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P00LogH4 = N3.frac (15616259098585370290760564) (139901187600989310412147275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15544576400109923379127475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7964744275049656848121 : Int) * (1 : Int) * (15544576400109923379127475 : Int) = (7964744275049656848121 : Int) * 1413143309100902125375225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH5) = N3.frac (7964744275049656848121) (15544576400109923379127475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15544576400109923379127475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139901187600989310412147275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15544576400109923379127475 + (7964744275049656848121 : Int) * 9) * (139901187600989310412147275 : Int) = (15616259098585370290760564 : Int) * 9 * 15544576400109923379127475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH5)) = N3.frac (15616259098585370290760564) (139901187600989310412147275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139901187600989310412147275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139901187600989310412147275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15616259098585370290760564 : Int) * 139901187600989310412147275 = (15616259098585370290760564 : Int) * 139901187600989310412147275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH5)) = q11EdgeS000G014082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 4 1 q11EdgeS000G014082P00LogH5 q11EdgeS000G014082P00LogH4 q11EdgeS000G014082P00LogH5_exact hBridge32
theorem q11EdgeS000G014082P00LogH3_exact : hsum (q11EdgeS000G014082P00LogY ^ 2) 3 3 = q11EdgeS000G014082P00LogH3 := by
  have hBridge1 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt2 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge6 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge8 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P00LogH3 = N3.frac (198571083765380182560706419108577238460410206363583) (1383902990355256930726354954404991324019001353833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P00LogH4 = N3.frac (15616259098585370290760564) (139901187600989310412147275) := rfl
  have hInt19 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139901187600989310412147275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197700427193608132960907850629284474859857336261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7964744275049656848121 : Int) * (15616259098585370290760564 : Int) * (197700427193608132960907850629284474859857336261875 : Int) = (124379510253149942828366925613251942936124300244 : Int) * 1413143309100902125375225 * 139901187600989310412147275 := rfl
  have hBridge23 : ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH4) = N3.frac (124379510253149942828366925613251942936124300244) (197700427193608132960907850629284474859857336261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197700427193608132960907850629284474859857336261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1383902990355256930726354954404991324019001353833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197700427193608132960907850629284474859857336261875 + (124379510253149942828366925613251942936124300244 : Int) * 7) * (1383902990355256930726354954404991324019001353833125 : Int) = (198571083765380182560706419108577238460410206363583 : Int) * 7 * 197700427193608132960907850629284474859857336261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH4)) = N3.frac (198571083765380182560706419108577238460410206363583) (1383902990355256930726354954404991324019001353833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1383902990355256930726354954404991324019001353833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383902990355256930726354954404991324019001353833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198571083765380182560706419108577238460410206363583 : Int) * 1383902990355256930726354954404991324019001353833125 = (198571083765380182560706419108577238460410206363583 : Int) * 1383902990355256930726354954404991324019001353833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH4)) = q11EdgeS000G014082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 3 2 q11EdgeS000G014082P00LogH4 q11EdgeS000G014082P00LogH3 q11EdgeS000G014082P00LogH4_exact hBridge32
theorem q11EdgeS000G014082P00LogH2_exact : hsum (q11EdgeS000G014082P00LogY ^ 2) 2 4 = q11EdgeS000G014082P00LogH2 := by
  have hBridge1 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt2 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge6 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge8 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P00LogH2 = N3.frac (392712218155663041200756589656820402610147211397007691026284877885268243168) (1955653251265261617671799942563731855976041024997915742845293990882659328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P00LogH3 = N3.frac (198571083765380182560706419108577238460410206363583) (1383902990355256930726354954404991324019001353833125) := rfl
  have hInt19 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1383902990355256930726354954404991324019001353833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1955653251265261617671799942563731855976041024997915742845293990882659328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7964744275049656848121 : Int) * (198571083765380182560706419108577238460410206363583 : Int) * (1955653251265261617671799942563731855976041024997915742845293990882659328125 : Int) = (1581567902610717666396601144074031414939006397424542457226079708736377543 : Int) * 1413143309100902125375225 * 1383902990355256930726354954404991324019001353833125 := rfl
  have hBridge23 : ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH3) = N3.frac (1581567902610717666396601144074031414939006397424542457226079708736377543) (1955653251265261617671799942563731855976041024997915742845293990882659328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1955653251265261617671799942563731855976041024997915742845293990882659328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1955653251265261617671799942563731855976041024997915742845293990882659328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1955653251265261617671799942563731855976041024997915742845293990882659328125 + (1581567902610717666396601144074031414939006397424542457226079708736377543 : Int) * 5) * (1955653251265261617671799942563731855976041024997915742845293990882659328125 : Int) = (392712218155663041200756589656820402610147211397007691026284877885268243168 : Int) * 5 * 1955653251265261617671799942563731855976041024997915742845293990882659328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH3)) = N3.frac (392712218155663041200756589656820402610147211397007691026284877885268243168) (1955653251265261617671799942563731855976041024997915742845293990882659328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1955653251265261617671799942563731855976041024997915742845293990882659328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1955653251265261617671799942563731855976041024997915742845293990882659328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392712218155663041200756589656820402610147211397007691026284877885268243168 : Int) * 1955653251265261617671799942563731855976041024997915742845293990882659328125 = (392712218155663041200756589656820402610147211397007691026284877885268243168 : Int) * 1955653251265261617671799942563731855976041024997915742845293990882659328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH3)) = q11EdgeS000G014082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 2 3 q11EdgeS000G014082P00LogH3 q11EdgeS000G014082P00LogH2 q11EdgeS000G014082P00LogH3_exact hBridge32
theorem q11EdgeS000G014082P00LogH1_exact : hsum (q11EdgeS000G014082P00LogY ^ 2) 1 5 = q11EdgeS000G014082P00LogH1 := by
  have hBridge1 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt2 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge6 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge8 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P00LogH1 = N3.frac (924333954706940638682889723261694621989553131853112099616505576907677484871143548730957875212121703) (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P00LogH2 = N3.frac (392712218155663041200756589656820402610147211397007691026284877885268243168) (1955653251265261617671799942563731855976041024997915742845293990882659328125) := rfl
  have hInt19 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1955653251265261617671799942563731855976041024997915742845293990882659328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7964744275049656848121 : Int) * (392712218155663041200756589656820402610147211397007691026284877885268243168 : Int) * (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 : Int) = (3127852391297369117205031951510643451835243709125717911282364246802925469411663660014337871887328 : Int) * 1413143309100902125375225 * 1955653251265261617671799942563731855976041024997915742845293990882659328125 := rfl
  have hBridge23 : ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH2) = N3.frac (3127852391297369117205031951510643451835243709125717911282364246802925469411663660014337871887328) (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 + (3127852391297369117205031951510643451835243709125717911282364246802925469411663660014337871887328 : Int) * 3) * (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 : Int) = (924333954706940638682889723261694621989553131853112099616505576907677484871143548730957875212121703 : Int) * 3 * 2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH2)) = N3.frac (924333954706940638682889723261694621989553131853112099616505576907677484871143548730957875212121703) (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (924333954706940638682889723261694621989553131853112099616505576907677484871143548730957875212121703 : Int) * 2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 = (924333954706940638682889723261694621989553131853112099616505576907677484871143548730957875212121703 : Int) * 2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH2)) = q11EdgeS000G014082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 1 4 q11EdgeS000G014082P00LogH2 q11EdgeS000G014082P00LogH1 q11EdgeS000G014082P00LogH2_exact hBridge32
theorem q11EdgeS000G014082P00LogH0_exact : hsum (q11EdgeS000G014082P00LogY ^ 2) 0 6 = q11EdgeS000G014082P00LogH0 := by
  have hBridge1 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt2 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge6 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge8 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P00LogH0 = N3.frac (3912750802944803152415234487041853328816337801004992696897806641725426057308047045036296125536034899196387238225172993948188) (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P00LogH1 = N3.frac (924333954706940638682889723261694621989553131853112099616505576907677484871143548730957875212121703) (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125) := rfl
  have hInt19 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7964744275049656848121 : Int) * (924333954706940638682889723261694621989553131853112099616505576907677484871143548730957875212121703 : Int) * (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 : Int) = (7362083573986114265516355308164555559758980107316612483070882363992840690951093718163177902316832882072757523064038870063 : Int) * 1413143309100902125375225 * 2763618306946929808697054073930551935613153664431959145115669637982623678205195655212830612020703125 := rfl
  have hBridge23 : ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH1) = N3.frac (7362083573986114265516355308164555559758980107316612483070882363992840690951093718163177902316832882072757523064038870063) (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 + (7362083573986114265516355308164555559758980107316612483070882363992840690951093718163177902316832882072757523064038870063 : Int) * 1) * (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 : Int) = (3912750802944803152415234487041853328816337801004992696897806641725426057308047045036296125536034899196387238225172993948188 : Int) * 1 * 3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH1)) = N3.frac (3912750802944803152415234487041853328816337801004992696897806641725426057308047045036296125536034899196387238225172993948188) (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3912750802944803152415234487041853328816337801004992696897806641725426057308047045036296125536034899196387238225172993948188 : Int) * 3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 = (3912750802944803152415234487041853328816337801004992696897806641725426057308047045036296125536034899196387238225172993948188 : Int) * 3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P00LogY ^ 2) * q11EdgeS000G014082P00LogH1)) = q11EdgeS000G014082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 0 5 q11EdgeS000G014082P00LogH1 q11EdgeS000G014082P00LogH0 q11EdgeS000G014082P00LogH1_exact hBridge32
theorem q11EdgeS000G014082P00LogP0_exact : (q11EdgeS000G014082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P00LogP0 := by
  have hBridge1 : q11EdgeS000G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082P00LogP1_exact : (q11EdgeS000G014082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P00LogP1 := by
  have hBridge1 : q11EdgeS000G014082P00LogP1 = N3.frac (7964744275049656848121) (1413143309100902125375225) := rfl
  have hBridge2 : q11EdgeS000G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt4 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge8 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge10 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7964744275049656848121 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1 * 1413143309100902125375225 := rfl
  have hBridge15 : (q11EdgeS000G014082P00LogP0 * (q11EdgeS000G014082P00LogY ^ 2)) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7964744275049656848121 : Int) * 1413143309100902125375225 = (7964744275049656848121 : Int) * 1413143309100902125375225 := rfl
  have hBridge19 : (q11EdgeS000G014082P00LogP0 * (q11EdgeS000G014082P00LogY ^ 2)) = q11EdgeS000G014082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 0 q11EdgeS000G014082P00LogP0 q11EdgeS000G014082P00LogP1 q11EdgeS000G014082P00LogP0_exact hBridge19
theorem q11EdgeS000G014082P00LogP2_exact : (q11EdgeS000G014082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P00LogP2 := by
  have hBridge1 : q11EdgeS000G014082P00LogP2 = N3.frac (63437151366936283818575024317115312061230641) (1996974012056647807685937885144287624847043800625) := rfl
  have hBridge2 : q11EdgeS000G014082P00LogP1 = N3.frac (7964744275049656848121) (1413143309100902125375225) := rfl
  have hBridge3 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt4 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge8 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge10 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge9.trans hBridge8
  have hInt11 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1996974012056647807685937885144287624847043800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7964744275049656848121 : Int) * (7964744275049656848121 : Int) * (1996974012056647807685937885144287624847043800625 : Int) = (63437151366936283818575024317115312061230641 : Int) * 1413143309100902125375225 * 1413143309100902125375225 := rfl
  have hBridge15 : (q11EdgeS000G014082P00LogP1 * (q11EdgeS000G014082P00LogY ^ 2)) = N3.frac (63437151366936283818575024317115312061230641) (1996974012056647807685937885144287624847043800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1996974012056647807685937885144287624847043800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996974012056647807685937885144287624847043800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63437151366936283818575024317115312061230641 : Int) * 1996974012056647807685937885144287624847043800625 = (63437151366936283818575024317115312061230641 : Int) * 1996974012056647807685937885144287624847043800625 := rfl
  have hBridge19 : (q11EdgeS000G014082P00LogP1 * (q11EdgeS000G014082P00LogY ^ 2)) = q11EdgeS000G014082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 1 q11EdgeS000G014082P00LogP1 q11EdgeS000G014082P00LogP2 q11EdgeS000G014082P00LogP1_exact hBridge19
theorem q11EdgeS000G014082P00LogP3_exact : (q11EdgeS000G014082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P00LogP3 := by
  have hBridge1 : q11EdgeS000G014082P00LogP3 = N3.frac (505260688175264279824427406174393096155684074151198324392488475561) (2822010463586236100536507853627318695492122691194683611609370838214515625) := rfl
  have hBridge2 : q11EdgeS000G014082P00LogP2 = N3.frac (63437151366936283818575024317115312061230641) (1996974012056647807685937885144287624847043800625) := rfl
  have hBridge3 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt4 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge8 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge10 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge9.trans hBridge8
  have hInt11 : (1996974012056647807685937885144287624847043800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2822010463586236100536507853627318695492122691194683611609370838214515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63437151366936283818575024317115312061230641 : Int) * (7964744275049656848121 : Int) * (2822010463586236100536507853627318695492122691194683611609370838214515625 : Int) = (505260688175264279824427406174393096155684074151198324392488475561 : Int) * 1996974012056647807685937885144287624847043800625 * 1413143309100902125375225 := rfl
  have hBridge15 : (q11EdgeS000G014082P00LogP2 * (q11EdgeS000G014082P00LogY ^ 2)) = N3.frac (505260688175264279824427406174393096155684074151198324392488475561) (2822010463586236100536507853627318695492122691194683611609370838214515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2822010463586236100536507853627318695492122691194683611609370838214515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2822010463586236100536507853627318695492122691194683611609370838214515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (505260688175264279824427406174393096155684074151198324392488475561 : Int) * 2822010463586236100536507853627318695492122691194683611609370838214515625 = (505260688175264279824427406174393096155684074151198324392488475561 : Int) * 2822010463586236100536507853627318695492122691194683611609370838214515625 := rfl
  have hBridge19 : (q11EdgeS000G014082P00LogP2 * (q11EdgeS000G014082P00LogY ^ 2)) = q11EdgeS000G014082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 2 q11EdgeS000G014082P00LogP2 q11EdgeS000G014082P00LogP3 q11EdgeS000G014082P00LogP2_exact hBridge19
theorem q11EdgeS000G014082P00LogP4_exact : (q11EdgeS000G014082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P00LogP4 := by
  have hBridge1 : q11EdgeS000G014082P00LogP4 = N3.frac (4024272173551586022597837227452875100459701053919586091635649995912459653099175397270881) (3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625) := rfl
  have hBridge2 : q11EdgeS000G014082P00LogP3 = N3.frac (505260688175264279824427406174393096155684074151198324392488475561) (2822010463586236100536507853627318695492122691194683611609370838214515625) := rfl
  have hBridge3 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt4 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge8 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge10 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge9.trans hBridge8
  have hInt11 : (2822010463586236100536507853627318695492122691194683611609370838214515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (505260688175264279824427406174393096155684074151198324392488475561 : Int) * (7964744275049656848121 : Int) * (3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625 : Int) = (4024272173551586022597837227452875100459701053919586091635649995912459653099175397270881 : Int) * 2822010463586236100536507853627318695492122691194683611609370838214515625 * 1413143309100902125375225 := rfl
  have hBridge15 : (q11EdgeS000G014082P00LogP3 * (q11EdgeS000G014082P00LogY ^ 2)) = N3.frac (4024272173551586022597837227452875100459701053919586091635649995912459653099175397270881) (3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4024272173551586022597837227452875100459701053919586091635649995912459653099175397270881 : Int) * 3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625 = (4024272173551586022597837227452875100459701053919586091635649995912459653099175397270881 : Int) * 3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625 := rfl
  have hBridge19 : (q11EdgeS000G014082P00LogP3 * (q11EdgeS000G014082P00LogY ^ 2)) = q11EdgeS000G014082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 3 q11EdgeS000G014082P00LogP3 q11EdgeS000G014082P00LogP4 q11EdgeS000G014082P00LogP3_exact hBridge19
theorem q11EdgeS000G014082P00LogP5_exact : (q11EdgeS000G014082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P00LogP5 := by
  have hBridge1 : q11EdgeS000G014082P00LogP5 = N3.frac (32052298755536633862775762345019967065743160987965799626240217209147071883506282532439586168608894975712864601) (5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625) := rfl
  have hBridge2 : q11EdgeS000G014082P00LogP4 = N3.frac (4024272173551586022597837227452875100459701053919586091635649995912459653099175397270881) (3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625) := rfl
  have hBridge3 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt4 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge8 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge10 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge9.trans hBridge8
  have hInt11 : (3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4024272173551586022597837227452875100459701053919586091635649995912459653099175397270881 : Int) * (7964744275049656848121 : Int) * (5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625 : Int) = (32052298755536633862775762345019967065743160987965799626240217209147071883506282532439586168608894975712864601 : Int) * 3987905204829624543574392603074389517479298217073534119936031223640149607799705130177244750390625 * 1413143309100902125375225 := rfl
  have hBridge15 : (q11EdgeS000G014082P00LogP4 * (q11EdgeS000G014082P00LogY ^ 2)) = N3.frac (32052298755536633862775762345019967065743160987965799626240217209147071883506282532439586168608894975712864601) (5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32052298755536633862775762345019967065743160987965799626240217209147071883506282532439586168608894975712864601 : Int) * 5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625 = (32052298755536633862775762345019967065743160987965799626240217209147071883506282532439586168608894975712864601 : Int) * 5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625 := rfl
  have hBridge19 : (q11EdgeS000G014082P00LogP4 * (q11EdgeS000G014082P00LogY ^ 2)) = q11EdgeS000G014082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 4 q11EdgeS000G014082P00LogP4 q11EdgeS000G014082P00LogP5 q11EdgeS000G014082P00LogP4_exact hBridge19
theorem q11EdgeS000G014082P00LogP6_exact : (q11EdgeS000G014082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P00LogP6 := by
  have hBridge1 : q11EdgeS000G014082P00LogP6 = N3.frac (255288363015341645242546988681833799033813037404599976636067779812093147449386797367251836596459548757868006570323522976197694264721) (7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625) := rfl
  have hBridge2 : q11EdgeS000G014082P00LogP5 = N3.frac (32052298755536633862775762345019967065743160987965799626240217209147071883506282532439586168608894975712864601) (5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625) := rfl
  have hBridge3 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hInt4 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge8 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge10 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge9.trans hBridge8
  have hInt11 : (5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32052298755536633862775762345019967065743160987965799626240217209147071883506282532439586168608894975712864601 : Int) * (7964744275049656848121 : Int) * (7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625 : Int) = (255288363015341645242546988681833799033813037404599976636067779812093147449386797367251836596459548757868006570323522976197694264721 : Int) * 5635481557533646519696562960654673554482797721353067942878406579165127296705766163518229361664816834508390304043447265625 * 1413143309100902125375225 := rfl
  have hBridge15 : (q11EdgeS000G014082P00LogP5 * (q11EdgeS000G014082P00LogY ^ 2)) = N3.frac (255288363015341645242546988681833799033813037404599976636067779812093147449386797367251836596459548757868006570323522976197694264721) (7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255288363015341645242546988681833799033813037404599976636067779812093147449386797367251836596459548757868006570323522976197694264721 : Int) * 7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625 = (255288363015341645242546988681833799033813037404599976636067779812093147449386797367251836596459548757868006570323522976197694264721 : Int) * 7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625 := rfl
  have hBridge19 : (q11EdgeS000G014082P00LogP5 * (q11EdgeS000G014082P00LogY ^ 2)) = q11EdgeS000G014082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00LogY ^ 2) 5 q11EdgeS000G014082P00LogP5 q11EdgeS000G014082P00LogP6 q11EdgeS000G014082P00LogP5_exact hBridge19
def q11EdgeS000G014082P00LogPositive : QI := ⟨((1689648694267 : Rat) / 1099511627776), ((1689648694269 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P00LogPositive_exact : logPos q11EdgeS000G014082P00LogArgument q11EdgeS000G014082P00LogK = q11EdgeS000G014082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082P00LogArgument q11EdgeS000G014082P00LogK q11EdgeS000G014082P00LogDown q11EdgeS000G014082P00LogUp q11EdgeS000G014082P00LogY q11EdgeS000G014082P00LogH0 q11EdgeS000G014082P00LogP6 q11EdgeS000G014082P00LogPositive
    q11EdgeS000G014082P00LogDown_exact q11EdgeS000G014082P00LogUp_exact q11EdgeS000G014082P00LogY_exact q11EdgeS000G014082P00LogH0_exact q11EdgeS000G014082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P00LogDown = N3.frac (639001229877) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G014082P00LogUp = N3.frac (1278002459755) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P00LogY = N3.frac (89245415989) (1188757043765) := rfl
  have hBridge7 : q11EdgeS000G014082P00LogH0 = N3.frac (3912750802944803152415234487041853328816337801004992696897806641725426057308047045036296125536034899196387238225172993948188) (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125) := rfl
  have hBridge8 : q11EdgeS000G014082P00LogP6 = N3.frac (255288363015341645242546988681833799033813037404599976636067779812093147449386797367251836596459548757868006570323522976197694264721) (7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (639001229877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639001229876 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188757043765 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188757043764 rfl
  have hInt15 : (0 : Int) * 1188757043765 ≤ (89245415989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89245415989 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G014082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89245415989 : Int) * (3912750802944803152415234487041853328816337801004992696897806641725426057308047045036296125536034899196387238225172993948188 : Int) * (4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 : Int) = (349195073070102723543016171857029230383738468030236075500551743562472733202716812051446465327252400188403260881336405896394617572777932 : Int) * 1188757043765 * 3905388719370817038149718131733688773256578820897676084414735759361433216617095951318132947633718066314314480702108955078125 := rfl
  have hBridge21 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0) = N3.frac (349195073070102723543016171857029230383738468030236075500551743562472733202716812051446465327252400188403260881336405896394617572777932) (4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (349195073070102723543016171857029230383738468030236075500551743562472733202716812051446465327252400188403260881336405896394617572777932 : Int) * (4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 : Int) = (698390146140205447086032343714058460767476936060472151001103487124945466405433624102892930654504800376806521762672811792789235145555864 : Int) * 1 * 4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) = N3.frac (698390146140205447086032343714058460767476936060472151001103487124945466405433624102892930654504800376806521762672811792789235145555864) (4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9466955653256215043241677395864258650564554372364245489416453003784469305984112533245633347382481587732300283184446102742752603444400482187859903653564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89245415989 : Int) * (255288363015341645242546988681833799033813037404599976636067779812093147449386797367251836596459548757868006570323522976197694264721 : Int) * (9466955653256215043241677395864258650564554372364245489416453003784469305984112533245633347382481587732300283184446102742752603444400482187859903653564453125 : Int) = (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069 : Int) * 1188757043765 * 7963743056590203188348362918408182266376103345270801840611504663629293204791303374494737917522484937931593231087823957448105126386704453369140625 := rfl
  have hBridge31 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) = N3.frac (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069) (9466955653256215043241677395864258650564554372364245489416453003784469305984112533245633347382481587732300283184446102742752603444400482187859903653564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188757043765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89245415989 : Int) * (89245415989 : Int) * (1413143309100902125375225 : Int) = (7964744275049656848121 : Int) * 1188757043765 * 1188757043765 := rfl
  have hBridge36 : (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) = N3.frac (7964744275049656848121) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G014082P00LogY ^ 2) = (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogY) := pow_two q11EdgeS000G014082P00LogY
  have hBridge38 : (q11EdgeS000G014082P00LogY ^ 2) = N3.frac (7964744275049656848121) (1413143309100902125375225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1413143309100902125375225 - (7964744275049656848121 : Int) * 1) * (1413143309100902125375225 : Int) = (1405178564825852468527104 : Int) * 1 * 1413143309100902125375225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2)) = N3.frac (1405178564825852468527104) (1413143309100902125375225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9466955653256215043241677395864258650564554372364245489416453003784469305984112533245633347382481587732300283184446102742752603444400482187859903653564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1413143309100902125375225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9413598091885178235179563579962890201411225474748921342531186655770778849740454458783471261177430554329350795183099709202835357640274173079689625600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1405178564825852468527104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069 : Int) * 1413143309100902125375225 * (9413598091885178235179563579962890201411225474748921342531186655770778849740454458783471261177430554329350795183099709202835357640274173079689625600000000000 : Int) = (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069 : Int) * 9466955653256215043241677395864258650564554372364245489416453003784469305984112533245633347382481587732300283184446102742752603444400482187859903653564453125 * (1405178564825852468527104 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))) = N3.frac (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069) (9413598091885178235179563579962890201411225474748921342531186655770778849740454458783471261177430554329350795183099709202835357640274173079689625600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9413598091885178235179563579962890201411225474748921342531186655770778849740454458783471261177430554329350795183099709202835357640274173079689625600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4706799045942589117589781789981445100705612737374460671265593327885389424870227229391735630588715277164675397591549854601417678820137086539844812800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069 : Int) * (4706799045942589117589781789981445100705612737374460671265593327885389424870227229391735630588715277164675397591549854601417678820137086539844812800000000000 : Int) = (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069 : Int) * 1 * 9413598091885178235179563579962890201411225474748921342531186655770778849740454458783471261177430554329350795183099709202835357640274173079689625600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2)))) = N3.frac (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069) (4706799045942589117589781789981445100705612737374460671265593327885389424870227229391735630588715277164675397591549854601417678820137086539844812800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G014082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G014082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G014082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G014082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278002459755 : Int) * 549755813888 - (639001229877 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G014082P00LogUp - q11EdgeS000G014082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278002459754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (639001229877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1278002459754 : Int) = (1 : Int) * 1099511627776 * (639001229877 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G014082P00LogUp - q11EdgeS000G014082P00LogDown) / q11EdgeS000G014082P00LogDown) = N3.frac (1) (1278002459754) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4706799045942589117589781789981445100705612737374460671265593327885389424870227229391735630588715277164675397591549854601417678820137086539844812800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (40269280726397706894934799758730141417148020086425941298605631805241665079445277407018182617259008482408889512727704311589906807683395073729783398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((698390146140205447086032343714058460767476936060472151001103487124945466405433624102892930654504800376806521762672811792789235145555864 : Int) * 4706799045942589117589781789981445100705612737374460671265593327885389424870227229391735630588715277164675397591549854601417678820137086539844812800000000000 - (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069 : Int) * 4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625) * (40269280726397706894934799758730141417148020086425941298605631805241665079445277407018182617259008482408889512727704311589906807683395073729783398400000000000 : Int) = (6057795452109751119197730991675212031954585353377496486603655627542062098127191342801960643726221497135981238507200393883898220160384671878969654287422498631 : Int) * 4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 * 4706799045942589117589781789981445100705612737374460671265593327885389424870227229391735630588715277164675397591549854601417678820137086539844812800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))))) = N3.frac (6057795452109751119197730991675212031954585353377496486603655627542062098127191342801960643726221497135981238507200393883898220160384671878969654287422498631) (40269280726397706894934799758730141417148020086425941298605631805241665079445277407018182617259008482408889512727704311589906807683395073729783398400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G014082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (40269280726397706894934799758730141417148020086425941298605631805241665079445277407018182617259008482408889512727704311589906807683395073729783398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (393254694593727606395847653893849037276836133656503332994195623098063135541457787177911939621670004711024311647731487417870183668783155016892416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6057795452109751119197730991675212031954585353377496486603655627542062098127191342801960643726221497135981238507200393883898220160384671878969654287422498631 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 40269280726397706894934799758730141417148020086425941298605631805241665079445277407018182617259008482408889512727704311589906807683395073729783398400000000000) * (393254694593727606395847653893849037276836133656503332994195623098063135541457787177911939621670004711024311647731487417870183668783155016892416000000000000000000000 : Int) = (604324924311218603684224155069328607055033836425925013872237582300699408383405978628195616330730615638904265254794058361523732045117877163352532017346969816034722319 : Int) * 40269280726397706894934799758730141417148020086425941298605631805241665079445277407018182617259008482408889512727704311589906807683395073729783398400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))))) + ((q11EdgeS000G014082P00LogK : Rat) * L2.lo)) = N3.frac (604324924311218603684224155069328607055033836425925013872237582300699408383405978628195616330730615638904265254794058361523732045117877163352532017346969816034722319) (393254694593727606395847653893849037276836133656503332994195623098063135541457787177911939621670004711024311647731487417870183668783155016892416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4706799045942589117589781789981445100705612737374460671265593327885389424870227229391735630588715277164675397591549854601417678820137086539844812800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (72484705307515872410882639565714254550866436155566694337490137249434997143001499332632728711066215268336001122909867760861832253830111132713610117120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((698390146140205447086032343714058460767476936060472151001103487124945466405433624102892930654504800376806521762672811792789235145555864 : Int) * 4706799045942589117589781789981445100705612737374460671265593327885389424870227229391735630588715277164675397591549854601417678820137086539844812800000000000 + (22783316154455007518626768806789532162132870800025141817025549870529909196936839054004840162775286353507158483122707990322762570157665132024069 : Int) * 4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625) * (72484705307515872410882639565714254550866436155566694337490137249434997143001499332632728711066215268336001122909867760861832253830111132713610117120000000000 : Int) = (10904031813798253740693472999246955361997502753670087368307220903943676163564956738246794813350062043921779708132648729472296975694794350469306233803426838861 : Int) * 4642558348792431653083552151747758700355060030968030825667401871502129774739213857048294077868304240547276711381970183039605059619140625 * 4706799045942589117589781789981445100705612737374460671265593327885389424870227229391735630588715277164675397591549854601417678820137086539844812800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))))) = N3.frac (10904031813798253740693472999246955361997502753670087368307220903943676163564956738246794813350062043921779708132648729472296975694794350469306233803426838861) (72484705307515872410882639565714254550866436155566694337490137249434997143001499332632728711066215268336001122909867760861832253830111132713610117120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (72484705307515872410882639565714254550866436155566694337490137249434997143001499332632728711066215268336001122909867760861832253830111132713610117120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278002459754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (305842638428337014391909871585292213294795089263994490875485811179050620856546410686214045194372216322092831742235728948784102336835911952378101760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10904031813798253740693472999246955361997502753670087368307220903943676163564956738246794813350062043921779708132648729472296975694794350469306233803426838861 : Int) * 1278002459754 + (1 : Int) * 72484705307515872410882639565714254550866436155566694337490137249434997143001499332632728711066215268336001122909867760861832253830111132713610117120000000000) * (305842638428337014391909871585292213294795089263994490875485811179050620856546410686214045194372216322092831742235728948784102336835911952378101760000000000 : Int) = (46008573054240383663832086039524477521606920457679086799411989587298535632168877727945890409534333293256497600732270292101369620017968324838985835795049953 : Int) * 72484705307515872410882639565714254550866436155566694337490137249434997143001499332632728711066215268336001122909867760861832253830111132713610117120000000000 * 1278002459754 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))))) + ((q11EdgeS000G014082P00LogUp - q11EdgeS000G014082P00LogDown) / q11EdgeS000G014082P00LogDown)) = N3.frac (46008573054240383663832086039524477521606920457679086799411989587298535632168877727945890409534333293256497600732270292101369620017968324838985835795049953) (305842638428337014391909871585292213294795089263994490875485811179050620856546410686214045194372216322092831742235728948784102336835911952378101760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G014082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (305842638428337014391909871585292213294795089263994490875485811179050620856546410686214045194372216322092831742235728948784102336835911952378101760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14933722579508643280854974198500596352284916467968480999779580623977081096511055209287795175506455875102189049913853952577348746915816013299712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((46008573054240383663832086039524477521606920457679086799411989587298535632168877727945890409534333293256497600732270292101369620017968324838985835795049953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 305842638428337014391909871585292213294795089263994490875485811179050620856546410686214045194372216322092831742235728948784102336835911952378101760000000000) * (14933722579508643280854974198500596352284916467968480999779580623977081096511055209287795175506455875102189049913853952577348746915816013299712000000000000000000000 : Int) = (22949047758665700806177778522083003715121511677863836893790921974838082128102635865746871057637523974997759125141408025524487015521474678986096682017883051506903357 : Int) * 305842638428337014391909871585292213294795089263994490875485811179050620856546410686214045194372216322092831742235728948784102336835911952378101760000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))))) + ((q11EdgeS000G014082P00LogUp - q11EdgeS000G014082P00LogDown) / q11EdgeS000G014082P00LogDown)) + ((q11EdgeS000G014082P00LogK : Rat) * L2.hi)) = N3.frac (22949047758665700806177778522083003715121511677863836893790921974838082128102635865746871057637523974997759125141408025524487015521474678986096682017883051506903357) (14933722579508643280854974198500596352284916467968480999779580623977081096511055209287795175506455875102189049913853952577348746915816013299712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (393254694593727606395847653893849037276836133656503332994195623098063135541457787177911939621670004711024311647731487417870183668783155016892416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689648694267 : Int) * 393254694593727606395847653893849037276836133656503332994195623098063135541457787177911939621670004711024311647731487417870183668783155016892416000000000000000000000 ≤ (604324924311218603684224155069328607055033836425925013872237582300699408383405978628195616330730615638904265254794058361523732045117877163352532017346969816034722319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376248359999825099538374816901748465791385162603190953235931350566898117679545996285122134548264087645907508506006870511085110618438909309344779409476802699847532544 rfl
  have hInt114 : (604324924311218603684224155069328607055033836425925013872237582300699408383405978628195616330730615638904265254794058361523732045117877163352532017346969816034722319 : Int) * 1099511627776 < ((1689648694267 : Int)+1) * 393254694593727606395847653893849037276836133656503332994195623098063135541457787177911939621670004711024311647731487417870183668783155016892416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17006334593902506857472836992100571485450971053312379758264272531165017861911790892789805073405917065116803141724616906785073050344245707547636590523197300152467455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))))) + ((q11EdgeS000G014082P00LogK : Rat) * L2.lo))) = N3.frac (1689648694267) 1099511627776 := root129_rdn_cert (1689648694267 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14933722579508643280854974198500596352284916467968480999779580623977081096511055209287795175506455875102189049913853952577348746915816013299712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689648694269 : Int)-1) * 14933722579508643280854974198500596352284916467968480999779580623977081096511055209287795175506455875102189049913853952577348746915816013299712000000000000000000000 < (22949047758665700806177778522083003715121511677863836893790921974838082128102635865746871057637523974997759125141408025524487015521474678986096682017883051506903357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12361170703525982485732506939175842147465881720084650854520426826253190343558614038703637757241042381156415469050771083818282786386521177544446303957359756188844031 rfl
  have hInt118 : (22949047758665700806177778522083003715121511677863836893790921974838082128102635865746871057637523974997759125141408025524487015521474678986096682017883051506903357 : Int) * 1099511627776 ≤ (1689648694269 : Int) * 14933722579508643280854974198500596352284916467968480999779580623977081096511055209287795175506455875102189049913853952577348746915816013299712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2572551875982660795122467259324754204819034747883830145259153797723890752952441170584157418265413493945773580863082868759065960529294835755265696042640243811155968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))))) + ((q11EdgeS000G014082P00LogUp - q11EdgeS000G014082P00LogDown) / q11EdgeS000G014082P00LogDown)) + ((q11EdgeS000G014082P00LogK : Rat) * L2.hi))) = N3.frac (1689648694269) 1099511627776 := root129_rup_cert (1689648694269 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G014082P00LogPositive.lo = N3.frac (1689648694267) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G014082P00LogPositive.hi = N3.frac (1689648694269) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689648694267 : Int) * 1099511627776 = (1689648694267 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))))) + ((q11EdgeS000G014082P00LogK : Rat) * L2.lo))) = q11EdgeS000G014082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689648694269 : Int) * 1099511627776 = (1689648694269 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P00LogY * q11EdgeS000G014082P00LogP6) / ((1 : Rat) - (q11EdgeS000G014082P00LogY ^ 2))))) + ((q11EdgeS000G014082P00LogUp - q11EdgeS000G014082P00LogDown) / q11EdgeS000G014082P00LogDown)) + ((q11EdgeS000G014082P00LogK : Rat) * L2.hi))) = q11EdgeS000G014082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G014082P00LogValue : QI := ⟨((1689648694267 : Rat) / 1099511627776), ((1689648694269 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P00LogValue_exact : logI q11EdgeS000G014082P00LogArgument = q11EdgeS000G014082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082P00LogArgument q11EdgeS000G014082P00LogK q11EdgeS000G014082P00LogPositive q11EdgeS000G014082P00LogValue q11EdgeS000G014082P00LogK_exact q11EdgeS000G014082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P00LogArgument = N3.frac (116262403387180548657194791429700178284159121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (116262403387180548657194791429700178284159121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116262403387180548657194791429700178284159120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P00LogPositive.lo = N3.frac (1689648694267) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G014082P00LogPositive.hi = N3.frac (1689648694269) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082P00LogValue.lo = N3.frac (1689648694267) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G014082P00LogValue.hi = N3.frac (1689648694269) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689648694267 : Int) * 1099511627776 = (1689648694267 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G014082P00LogPositive.lo = q11EdgeS000G014082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689648694269 : Int) * 1099511627776 = (1689648694269 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082P00LogPositive.hi = q11EdgeS000G014082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082P00AtanMagnitude : Rat := ((3593917495529801536413 : Rat) / 42448275850000000000)
def q11EdgeS000G014082P00AtanReduced : Rat := ((42448275850000000000 : Rat) / 3593917495529801536413)
def q11EdgeS000G014082P00AtanRatio : Rat := ((42448275850000000000 : Rat) / 3593917495529801536413)
def q11EdgeS000G014082P00AtanDown : Rat := ((12986489793 : Rat) / 1099511627776)
def q11EdgeS000G014082P00AtanUp : Rat := ((6493244897 : Rat) / 549755813888)
def q11EdgeS000G014082P00AtanIndex : Nat := 0
theorem q11EdgeS000G014082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082P00AtanArgument = q11EdgeS000G014082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082P00AtanArgument = N3.frac (3593917495529801536413) (42448275850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt5 : (0 : Int) * 42448275850000000000 ≤ (3593917495529801536413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593917495529801536413 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082P00AtanMagnitude = N3.frac (3593917495529801536413) (42448275850000000000) := rfl
  have hInt8 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3593917495529801536413 : Int) * 42448275850000000000 = (3593917495529801536413 : Int) * 42448275850000000000 := rfl
  have hBridge11 : q11EdgeS000G014082P00AtanArgument = q11EdgeS000G014082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082P00AtanMagnitude = q11EdgeS000G014082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G014082P00AtanMagnitude = N3.frac (3593917495529801536413) (42448275850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt5 : (1 : Int) * 42448275850000000000 < (3593917495529801536413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3551469219679801536412 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 42448275850000000000 * (3593917495529801536413 : Int) = (42448275850000000000 : Int) * 1 * (3593917495529801536413 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082P00AtanMagnitude) = N3.frac (42448275850000000000) (3593917495529801536413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082P00AtanReduced = N3.frac (42448275850000000000) (3593917495529801536413) := rfl
  have hInt14 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (42448275850000000000 : Int) * 3593917495529801536413 = (42448275850000000000 : Int) * 3593917495529801536413 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082P00AtanMagnitude) = q11EdgeS000G014082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082P00AtanIndex_exact : atIdx q11EdgeS000G014082P00AtanReduced = q11EdgeS000G014082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G014082P00AtanReduced = N3.frac (42448275850000000000) (3593917495529801536413) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3593917495529801536413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3593917495529801536412 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (42448275850000000000 : Int) * 8 < (1 : Int) * 3593917495529801536413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3254331288729801536412 rfl
  have hBridge13 : q11EdgeS000G014082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082P00AtanIndex]
theorem q11EdgeS000G014082P00AtanRatio_exact : (q11EdgeS000G014082P00AtanReduced - (q11EdgeS000G014082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082P00AtanReduced * ((q11EdgeS000G014082P00AtanIndex : Rat) / 4)) = q11EdgeS000G014082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G014082P00AtanReduced = N3.frac (42448275850000000000) (3593917495529801536413) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((42448275850000000000 : Int) * 1 - (0 : Int) * 3593917495529801536413) * (3593917495529801536413 : Int) = (42448275850000000000 : Int) * 3593917495529801536413 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082P00AtanReduced - ((q11EdgeS000G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (42448275850000000000) (3593917495529801536413) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42448275850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3593917495529801536413 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082P00AtanReduced * ((q11EdgeS000G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082P00AtanReduced * ((q11EdgeS000G014082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (42448275850000000000 : Int) * 1 * (3593917495529801536413 : Int) = (42448275850000000000 : Int) * 3593917495529801536413 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P00AtanReduced - ((q11EdgeS000G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P00AtanReduced * ((q11EdgeS000G014082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (42448275850000000000) (3593917495529801536413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082P00AtanRatio = N3.frac (42448275850000000000) (3593917495529801536413) := rfl
  have hInt35 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3593917495529801536413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (42448275850000000000 : Int) * 3593917495529801536413 = (42448275850000000000 : Int) * 3593917495529801536413 := rfl
  have hBridge38 : ((q11EdgeS000G014082P00AtanReduced - ((q11EdgeS000G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P00AtanReduced * ((q11EdgeS000G014082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082P00AtanDown_exact : rdn q11EdgeS000G014082P00AtanRatio = q11EdgeS000G014082P00AtanDown := by
  have hBridge1 : q11EdgeS000G014082P00AtanRatio = N3.frac (42448275850000000000) (3593917495529801536413) := rfl
  have hInt2 : 0 < (3593917495529801536413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12986489793 : Int) * 3593917495529801536413 ≤ (42448275850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3536279229656857667491 rfl
  have hInt4 : (42448275850000000000 : Int) * 1099511627776 < ((12986489793 : Int)+1) * 3593917495529801536413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57638265872943868921 rfl
  have hBridge5 : (rdn q11EdgeS000G014082P00AtanRatio) = N3.frac (12986489793) 1099511627776 := root129_rdn_cert (12986489793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12986489793 : Int) * 1099511627776 = (12986489793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082P00AtanRatio) = q11EdgeS000G014082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082P00AtanUp_exact : rup q11EdgeS000G014082P00AtanRatio = q11EdgeS000G014082P00AtanUp := by
  have hBridge1 : q11EdgeS000G014082P00AtanRatio = N3.frac (42448275850000000000) (3593917495529801536413) := rfl
  have hInt2 : 0 < (3593917495529801536413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12986489794 : Int)-1) * 3593917495529801536413 < (42448275850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3536279229656857667490 rfl
  have hInt4 : (42448275850000000000 : Int) * 1099511627776 ≤ (12986489794 : Int) * 3593917495529801536413 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57638265872943868922 rfl
  have hBridge5 : (rup q11EdgeS000G014082P00AtanRatio) = N3.frac (12986489794) 1099511627776 := root129_rup_cert (12986489794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P00AtanUp = N3.frac (6493244897) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12986489794 : Int) * 549755813888 = (6493244897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082P00AtanRatio) = q11EdgeS000G014082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082P00AtanH0 : Rat := ((994119977172009357936453556887826713179138764933977344678194497222404904342261795380026415038575138199573942418446651596637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G014082P00AtanH1 : Rat := ((822286183036623498582473420527176393735169306201113545426064366502704953865058757372915270712741481 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G014082P00AtanH2 : Rat := ((136033669021904257629637079471885479754257681568590789655960274028455947357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G014082P00AtanH3 : Rat := ((16074773868588282927486773174184634615641186347271 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G014082P00AtanH4 : Rat := ((13296666175506627683122295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G014082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P00AtanP1 : Rat := ((168648917143693182849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G014082P00AtanP2 : Rat := ((28442457253740288356181379863276147756801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G014082P00AtanP3 : Rat := ((4796789616749081041374269613429887047219334154315347276306049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G014082P00AtanP4 : Rat := ((808973374630843545860713097001871363752273872103898674271980902980112224241753601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G014082P00AtanP5 : Rat := ((136432483629570997846651476167556516603153020384551503137456095260210443006190285838010507568897189249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G014082P00AtanP6 : Rat := ((23009190627351795778174248109115992888734739974931905862898056035871600282019197423608703517923632909668735613038713990401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G014082P00AtanH6_exact : hsum (-q11EdgeS000G014082P00AtanDown ^ 2) 6 0 = q11EdgeS000G014082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge8 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (-168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082P00AtanH5_exact : hsum (-q11EdgeS000G014082P00AtanDown ^ 2) 5 1 = q11EdgeS000G014082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge8 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (-168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-168648917143693182849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH6)) = q11EdgeS000G014082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P00AtanDown ^ 2) 5 0 q11EdgeS000G014082P00AtanH6 q11EdgeS000G014082P00AtanH5 q11EdgeS000G014082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_51cef7d5c91c6fc2 : q11EdgeS000G014082P00AtanH4 = N3.frac (13296666175506627683122295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanH4_exact : hsum (-q11EdgeS000G014082P00AtanDown ^ 2) 4 2 = q11EdgeS000G014082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge8 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (-168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P00AtanH4 = N3.frac (13296666175506627683122295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51cef7d5c91c6fc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-168648917143693182849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-168648917143693182849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH5) = N3.frac (-168648917143693182849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-168648917143693182849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296666175506627683122295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH5)) = N3.frac (13296666175506627683122295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296666175506627683122295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296666175506627683122295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH5)) = q11EdgeS000G014082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P00AtanDown ^ 2) 4 1 q11EdgeS000G014082P00AtanH5 q11EdgeS000G014082P00AtanH4 q11EdgeS000G014082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e5e9eba284b41836 : q11EdgeS000G014082P00AtanH3 = N3.frac (16074773868588282927486773174184634615641186347271) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanH3_exact : hsum (-q11EdgeS000G014082P00AtanDown ^ 2) 3 3 = q11EdgeS000G014082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge8 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (-168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P00AtanH3 = N3.frac (16074773868588282927486773174184634615641186347271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5e9eba284b41836
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P00AtanH4 = N3.frac (13296666175506627683122295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51cef7d5c91c6fc2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-168648917143693182849 : Int) * (13296666175506627683122295 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-249163150235596107679997956354085796295946495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH4) = N3.frac (-249163150235596107679997956354085796295946495) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-249163150235596107679997956354085796295946495 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074773868588282927486773174184634615641186347271 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH4)) = N3.frac (16074773868588282927486773174184634615641186347271) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074773868588282927486773174184634615641186347271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074773868588282927486773174184634615641186347271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH4)) = q11EdgeS000G014082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P00AtanDown ^ 2) 3 2 q11EdgeS000G014082P00AtanH4 q11EdgeS000G014082P00AtanH3 q11EdgeS000G014082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0203ab7bdfcbc7a5 : q11EdgeS000G014082P00AtanH2 = N3.frac (136033669021904257629637079471885479754257681568590789655960274028455947357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanH2_exact : hsum (-q11EdgeS000G014082P00AtanDown ^ 2) 2 4 = q11EdgeS000G014082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge8 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (-168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P00AtanH2 = N3.frac (136033669021904257629637079471885479754257681568590789655960274028455947357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0203ab7bdfcbc7a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P00AtanH3 = N3.frac (16074773868588282927486773174184634615641186347271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5e9eba284b41836
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-168648917143693182849 : Int) * (16074773868588282927486773174184634615641186347271 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2710993206267149655365617063849192891715698166374023880680694215155079 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH3) = N3.frac (-2710993206267149655365617063849192891715698166374023880680694215155079) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2710993206267149655365617063849192891715698166374023880680694215155079 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136033669021904257629637079471885479754257681568590789655960274028455947357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH3)) = N3.frac (136033669021904257629637079471885479754257681568590789655960274028455947357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136033669021904257629637079471885479754257681568590789655960274028455947357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136033669021904257629637079471885479754257681568590789655960274028455947357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH3)) = q11EdgeS000G014082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P00AtanDown ^ 2) 2 3 q11EdgeS000G014082P00AtanH3 q11EdgeS000G014082P00AtanH2 q11EdgeS000G014082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f68b1848d7054895 : q11EdgeS000G014082P00AtanH1 = N3.frac (822286183036623498582473420527176393735169306201113545426064366502704953865058757372915270712741481) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanH1_exact : hsum (-q11EdgeS000G014082P00AtanDown ^ 2) 1 5 = q11EdgeS000G014082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge8 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (-168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P00AtanH1 = N3.frac (822286183036623498582473420527176393735169306201113545426064366502704953865058757372915270712741481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f68b1848d7054895
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P00AtanH2 = N3.frac (136033669021904257629637079471885479754257681568590789655960274028455947357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0203ab7bdfcbc7a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-168648917143693182849 : Int) * (136033669021904257629637079471885479754257681568590789655960274028455947357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-22941930975627713203312116033723462290644968732590334515550836283213520162618128641710919280093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH2) = N3.frac (-22941930975627713203312116033723462290644968732590334515550836283213520162618128641710919280093) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-22941930975627713203312116033723462290644968732590334515550836283213520162618128641710919280093 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822286183036623498582473420527176393735169306201113545426064366502704953865058757372915270712741481 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH2)) = N3.frac (822286183036623498582473420527176393735169306201113545426064366502704953865058757372915270712741481) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822286183036623498582473420527176393735169306201113545426064366502704953865058757372915270712741481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822286183036623498582473420527176393735169306201113545426064366502704953865058757372915270712741481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH2)) = q11EdgeS000G014082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P00AtanDown ^ 2) 1 4 q11EdgeS000G014082P00AtanH2 q11EdgeS000G014082P00AtanH1 q11EdgeS000G014082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_954da942a3f637b1 : q11EdgeS000G014082P00AtanH0 = N3.frac (994119977172009357936453556887826713179138764933977344678194497222404904342261795380026415038575138199573942418446651596637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanH0_exact : hsum (-q11EdgeS000G014082P00AtanDown ^ 2) 0 6 = q11EdgeS000G014082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge8 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (-168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P00AtanH0 = N3.frac (994119977172009357936453556887826713179138764933977344678194497222404904342261795380026415038575138199573942418446651596637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_954da942a3f637b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P00AtanH1 = N3.frac (822286183036623498582473420527176393735169306201113545426064366502704953865058757372915270712741481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f68b1848d7054895
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-168648917143693182849 : Int) * (822286183036623498582473420527176393735169306201113545426064366502704953865058757372915270712741481 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-46225891450449081075324333332858437797965305273707761609355045744430134222064552387045974277926903248778791061133353123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH1) = N3.frac (-46225891450449081075324333332858437797965305273707761609355045744430134222064552387045974277926903248778791061133353123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-46225891450449081075324333332858437797965305273707761609355045744430134222064552387045974277926903248778791061133353123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994119977172009357936453556887826713179138764933977344678194497222404904342261795380026415038575138199573942418446651596637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH1)) = N3.frac (994119977172009357936453556887826713179138764933977344678194497222404904342261795380026415038575138199573942418446651596637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994119977172009357936453556887826713179138764933977344678194497222404904342261795380026415038575138199573942418446651596637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994119977172009357936453556887826713179138764933977344678194497222404904342261795380026415038575138199573942418446651596637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P00AtanDown ^ 2)) * q11EdgeS000G014082P00AtanH1)) = q11EdgeS000G014082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P00AtanDown ^ 2) 0 5 q11EdgeS000G014082P00AtanH1 q11EdgeS000G014082P00AtanH0 q11EdgeS000G014082P00AtanH1_exact hBridge33
theorem q11EdgeS000G014082P00AtanP0_exact : (q11EdgeS000G014082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5c064aee6e74613e : q11EdgeS000G014082P00AtanP1 = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanP1_exact : (q11EdgeS000G014082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G014082P00AtanP1 = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5c064aee6e74613e
  have hBridge2 : q11EdgeS000G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge10 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (168648917143693182849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P00AtanP0 * (q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168648917143693182849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (168648917143693182849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P00AtanP0 * (q11EdgeS000G014082P00AtanDown ^ 2)) = q11EdgeS000G014082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00AtanDown ^ 2) 0 q11EdgeS000G014082P00AtanP0 q11EdgeS000G014082P00AtanP1 q11EdgeS000G014082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b2c11cfb0dd0a4dc : q11EdgeS000G014082P00AtanP2 = N3.frac (28442457253740288356181379863276147756801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanP2_exact : (q11EdgeS000G014082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G014082P00AtanP2 = N3.frac (28442457253740288356181379863276147756801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2c11cfb0dd0a4dc
  have hBridge2 : q11EdgeS000G014082P00AtanP1 = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5c064aee6e74613e
  have hBridge3 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge10 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168648917143693182849 : Int) * (168648917143693182849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (28442457253740288356181379863276147756801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P00AtanP1 * (q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (28442457253740288356181379863276147756801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28442457253740288356181379863276147756801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (28442457253740288356181379863276147756801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P00AtanP1 * (q11EdgeS000G014082P00AtanDown ^ 2)) = q11EdgeS000G014082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00AtanDown ^ 2) 1 q11EdgeS000G014082P00AtanP1 q11EdgeS000G014082P00AtanP2 q11EdgeS000G014082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_df1a27c292e0b7f1 : q11EdgeS000G014082P00AtanP3 = N3.frac (4796789616749081041374269613429887047219334154315347276306049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanP3_exact : (q11EdgeS000G014082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G014082P00AtanP3 = N3.frac (4796789616749081041374269613429887047219334154315347276306049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df1a27c292e0b7f1
  have hBridge2 : q11EdgeS000G014082P00AtanP2 = N3.frac (28442457253740288356181379863276147756801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2c11cfb0dd0a4dc
  have hBridge3 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge10 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28442457253740288356181379863276147756801 : Int) * (168648917143693182849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4796789616749081041374269613429887047219334154315347276306049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P00AtanP2 * (q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (4796789616749081041374269613429887047219334154315347276306049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4796789616749081041374269613429887047219334154315347276306049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4796789616749081041374269613429887047219334154315347276306049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P00AtanP2 * (q11EdgeS000G014082P00AtanDown ^ 2)) = q11EdgeS000G014082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00AtanDown ^ 2) 2 q11EdgeS000G014082P00AtanP2 q11EdgeS000G014082P00AtanP3 q11EdgeS000G014082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a5078e3e0950faed : q11EdgeS000G014082P00AtanP4 = N3.frac (808973374630843545860713097001871363752273872103898674271980902980112224241753601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanP4_exact : (q11EdgeS000G014082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G014082P00AtanP4 = N3.frac (808973374630843545860713097001871363752273872103898674271980902980112224241753601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5078e3e0950faed
  have hBridge2 : q11EdgeS000G014082P00AtanP3 = N3.frac (4796789616749081041374269613429887047219334154315347276306049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df1a27c292e0b7f1
  have hBridge3 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge10 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4796789616749081041374269613429887047219334154315347276306049 : Int) * (168648917143693182849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (808973374630843545860713097001871363752273872103898674271980902980112224241753601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P00AtanP3 * (q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (808973374630843545860713097001871363752273872103898674271980902980112224241753601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (808973374630843545860713097001871363752273872103898674271980902980112224241753601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (808973374630843545860713097001871363752273872103898674271980902980112224241753601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P00AtanP3 * (q11EdgeS000G014082P00AtanDown ^ 2)) = q11EdgeS000G014082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00AtanDown ^ 2) 3 q11EdgeS000G014082P00AtanP3 q11EdgeS000G014082P00AtanP4 q11EdgeS000G014082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_757874c044e8a8fa : q11EdgeS000G014082P00AtanP5 = N3.frac (136432483629570997846651476167556516603153020384551503137456095260210443006190285838010507568897189249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanP5_exact : (q11EdgeS000G014082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G014082P00AtanP5 = N3.frac (136432483629570997846651476167556516603153020384551503137456095260210443006190285838010507568897189249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_757874c044e8a8fa
  have hBridge2 : q11EdgeS000G014082P00AtanP4 = N3.frac (808973374630843545860713097001871363752273872103898674271980902980112224241753601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5078e3e0950faed
  have hBridge3 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge10 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (808973374630843545860713097001871363752273872103898674271980902980112224241753601 : Int) * (168648917143693182849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (136432483629570997846651476167556516603153020384551503137456095260210443006190285838010507568897189249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P00AtanP4 * (q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (136432483629570997846651476167556516603153020384551503137456095260210443006190285838010507568897189249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136432483629570997846651476167556516603153020384551503137456095260210443006190285838010507568897189249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (136432483629570997846651476167556516603153020384551503137456095260210443006190285838010507568897189249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P00AtanP4 * (q11EdgeS000G014082P00AtanDown ^ 2)) = q11EdgeS000G014082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00AtanDown ^ 2) 4 q11EdgeS000G014082P00AtanP4 q11EdgeS000G014082P00AtanP5 q11EdgeS000G014082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b6c56e063dd31150 : q11EdgeS000G014082P00AtanP6 = N3.frac (23009190627351795778174248109115992888734739974931905862898056035871600282019197423608703517923632909668735613038713990401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanP6_exact : (q11EdgeS000G014082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G014082P00AtanP6 = N3.frac (23009190627351795778174248109115992888734739974931905862898056035871600282019197423608703517923632909668735613038713990401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b6c56e063dd31150
  have hBridge2 : q11EdgeS000G014082P00AtanP5 = N3.frac (136432483629570997846651476167556516603153020384551503137456095260210443006190285838010507568897189249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_757874c044e8a8fa
  have hBridge3 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12986489793 : Int) * (12986489793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (168648917143693182849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P00AtanDown ^ 2) = (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanDown) := pow_two q11EdgeS000G014082P00AtanDown
  have hBridge10 : (q11EdgeS000G014082P00AtanDown ^ 2) = N3.frac (168648917143693182849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136432483629570997846651476167556516603153020384551503137456095260210443006190285838010507568897189249 : Int) * (168648917143693182849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23009190627351795778174248109115992888734739974931905862898056035871600282019197423608703517923632909668735613038713990401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P00AtanP5 * (q11EdgeS000G014082P00AtanDown ^ 2)) = N3.frac (23009190627351795778174248109115992888734739974931905862898056035871600282019197423608703517923632909668735613038713990401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23009190627351795778174248109115992888734739974931905862898056035871600282019197423608703517923632909668735613038713990401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23009190627351795778174248109115992888734739974931905862898056035871600282019197423608703517923632909668735613038713990401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P00AtanP5 * (q11EdgeS000G014082P00AtanDown ^ 2)) = q11EdgeS000G014082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P00AtanDown ^ 2) 5 q11EdgeS000G014082P00AtanP5 q11EdgeS000G014082P00AtanP6 q11EdgeS000G014082P00AtanP5_exact hBridge19
def q11EdgeS000G014082P00AtanSeries : QI := ⟨((202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Rat) / (5005 * 2 ^ 520)), ((202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G014082P00AtanShifted : QI := ⟨((202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Rat) / (5005 * 2 ^ 520)), ((202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G014082P00AtanPositive : QI := ⟨((510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G014082P00AtanValue : QI := ⟨((1714122940219 : Rat) / 1099511627776), ((1714122940221 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ef8e275095b672be : q11EdgeS000G014082P00AtanSeries.lo = N3.frac (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4cbc29e3247acae : q11EdgeS000G014082P00AtanSeries.hi = N3.frac (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanSeries_exact : atser q11EdgeS000G014082P00AtanRatio = q11EdgeS000G014082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082P00AtanRatio q11EdgeS000G014082P00AtanDown q11EdgeS000G014082P00AtanUp q11EdgeS000G014082P00AtanH0 q11EdgeS000G014082P00AtanP6 q11EdgeS000G014082P00AtanSeries
    q11EdgeS000G014082P00AtanDown_exact q11EdgeS000G014082P00AtanUp_exact q11EdgeS000G014082P00AtanH0_exact q11EdgeS000G014082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P00AtanDown = N3.frac (12986489793) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082P00AtanUp = N3.frac (6493244897) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G014082P00AtanH0 = N3.frac (994119977172009357936453556887826713179138764933977344678194497222404904342261795380026415038575138199573942418446651596637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_954da942a3f637b1
  have hBridge7 : q11EdgeS000G014082P00AtanP6 = N3.frac (23009190627351795778174248109115992888734739974931905862898056035871600282019197423608703517923632909668735613038713990401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b6c56e063dd31150
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12986489793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12986489793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (12986489793 : Int) * (994119977172009357936453556887826713179138764933977344678194497222404904342261795380026415038575138199573942418446651596637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (12910128936561692532142237659142306456653624151345723105556615707847528141153924184236567594968837733492331400165927175874753553626141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanH0) = N3.frac (12910128936561692532142237659142306456653624151345723105556615707847528141153924184236567594968837733492331400165927175874753553626141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12986489793 : Int) * (23009190627351795778174248109115992888734739974931905862898056035871600282019197423608703517923632909668735613038713990401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (298808619227295362493480365244484391902614285368962271358562462109388578921018228771746325461478451334891926049942856950188886476993 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanP6) = N3.frac (298808619227295362493480365244484391902614285368962271358562462109388578921018228771746325461478451334891926049942856950188886476993) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (298808619227295362493480365244484391902614285368962271358562462109388578921018228771746325461478451334891926049942856950188886476993 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (298808619227295362493480365244484391902614285368962271358562462109388578921018228771746325461478451334891926049942856950188886476993 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanP6) / (13 : Rat)) = N3.frac (298808619227295362493480365244484391902614285368962271358562462109388578921018228771746325461478451334891926049942856950188886476993) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((12910128936561692532142237659142306456653624151345723105556615707847528141153924184236567594968837733492331400165927175874753553626141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (298808619227295362493480365244484391902614285368962271358562462109388578921018228771746325461478451334891926049942856950188886476993 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanH0) - ((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanP6) / (13 : Rat))) = N3.frac (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((12910128936561692532142237659142306456653624151345723105556615707847528141153924184236567594968837733492331400165927175874753553626141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (298808619227295362493480365244484391902614285368962271358562462109388578921018228771746325461478451334891926049942856950188886476993 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (202896046677524006066981266375457969218150457916404822341974930851233790430696095754718866108763162306580216656155226488421491914163029110149439093320654350913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanH0) + ((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanP6) / (13 : Rat))) = N3.frac (202896046677524006066981266375457969218150457916404822341974930851233790430696095754718866108763162306580216656155226488421491914163029110149439093320654350913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6493244897 : Int) * 1099511627776 - (12986489793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G014082P00AtanUp - q11EdgeS000G014082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((202896046677524006066981266375457969218150457916404822341974930851233790430696095754718866108763162306580216656155226488421491914163029110149439093320654350913 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanH0) + ((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P00AtanUp - q11EdgeS000G014082P00AtanDown)) = N3.frac (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082P00AtanSeries.lo = N3.frac (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef8e275095b672be
  have hBridge52 : q11EdgeS000G014082P00AtanSeries.hi = N3.frac (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4cbc29e3247acae
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanH0) - ((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanP6) / (13 : Rat))) = q11EdgeS000G014082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanH0) + ((q11EdgeS000G014082P00AtanDown * q11EdgeS000G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P00AtanUp - q11EdgeS000G014082P00AtanDown)) = q11EdgeS000G014082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dd4fe5f220a912b2 : q11EdgeS000G014082P00AtanShifted.lo = N3.frac (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ec52a0c840e4700 : q11EdgeS000G014082P00AtanShifted.hi = N3.frac (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanShifted_exact : atanS q11EdgeS000G014082P00AtanReduced = q11EdgeS000G014082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082P00AtanReduced q11EdgeS000G014082P00AtanRatio q11EdgeS000G014082P00AtanIndex q11EdgeS000G014082P00AtanSeries q11EdgeS000G014082P00AtanShifted
    q11EdgeS000G014082P00AtanIndex_exact q11EdgeS000G014082P00AtanRatio_exact q11EdgeS000G014082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P00AtanSeries.lo = N3.frac (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef8e275095b672be
  have hBridge5 : q11EdgeS000G014082P00AtanSeries.hi = N3.frac (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4cbc29e3247acae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082P00AtanSeries.lo) = N3.frac (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082P00AtanSeries.hi) = N3.frac (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082P00AtanShifted.lo = N3.frac (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd4fe5f220a912b2
  have hBridge17 : q11EdgeS000G014082P00AtanShifted.hi = N3.frac (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ec52a0c840e4700
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082P00AtanSeries.lo) = q11EdgeS000G014082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082P00AtanSeries.hi) = q11EdgeS000G014082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9496dca349229679 : q11EdgeS000G014082P00AtanPositive.lo = N3.frac (510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c178a6390848c7b : q11EdgeS000G014082P00AtanPositive.hi = N3.frac (510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P00AtanPositive_exact : atanP q11EdgeS000G014082P00AtanMagnitude = q11EdgeS000G014082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082P00AtanMagnitude q11EdgeS000G014082P00AtanReduced q11EdgeS000G014082P00AtanShifted q11EdgeS000G014082P00AtanPositive
    q11EdgeS000G014082P00AtanReduced_exact q11EdgeS000G014082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P00AtanMagnitude = N3.frac (3593917495529801536413) (42448275850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt7 : (1 : Int) * 42448275850000000000 < (3593917495529801536413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3551469219679801536412 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082P00AtanShifted.lo = N3.frac (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd4fe5f220a912b2
  have hBridge24 : q11EdgeS000G014082P00AtanShifted.hi = N3.frac (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ec52a0c840e4700
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (202896046693148357561312807493522863353265255276676556046013111461283871013621081307511793037465294352412993971810160278684132061754746228424276961278636681793 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P00AtanShifted.hi) = N3.frac (510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (202896046677524006066981036292821164200721337936523584088993165838234056329747149661623041879557393122544062411484621150013964047379970654149587447878067066303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P00AtanShifted.lo) = N3.frac (510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082P00AtanPositive.lo = N3.frac (510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9496dca349229679
  have hBridge46 : q11EdgeS000G014082P00AtanPositive.hi = N3.frac (510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c178a6390848c7b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P00AtanShifted.hi) = q11EdgeS000G014082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P00AtanShifted.lo) = q11EdgeS000G014082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082P00AtanValue_exact : atanI q11EdgeS000G014082P00AtanArgument = q11EdgeS000G014082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082P00AtanArgument q11EdgeS000G014082P00AtanMagnitude q11EdgeS000G014082P00AtanPositive q11EdgeS000G014082P00AtanValue
    q11EdgeS000G014082P00AtanMagnitude_exact q11EdgeS000G014082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P00AtanArgument = N3.frac (3593917495529801536413) (42448275850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt7 : (0 : Int) * 42448275850000000000 ≤ (3593917495529801536413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593917495529801536413 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P00AtanPositive.lo = N3.frac (510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9496dca349229679
  have hBridge10 : q11EdgeS000G014082P00AtanPositive.hi = N3.frac (510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c178a6390848c7b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1714122940219 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175314708841153917983514578859283558402517543859563387933980397282075182823736229942469741650762422323385938878198258241693565631716346079530299719234779128901416527748661248 rfl
  have hInt13 : (510827242326489777184341304041299130659215677315446534091574932536186869327844381266889804765524086730857890339382927408716091388582118777550960022419767817530846981325249923 : Int) * 1099511627776 < ((1714122940219 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152351691009249883204805709793159116734368324949347397493297068664347810196371693001345594591060583807417818202970504866329081748526781765107885892461758471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G014082P00AtanPositive.lo) = N3.frac (1714122940219) 1099511627776 := root129_rdn_cert (1714122940219 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1714122940221 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175314710642523826501229819695738315120463665798162258707492000868350556067796936982606857484904202504578331347546829668153578110218944587582345405658095807319828135344603135 rfl
  have hInt17 : (510827242326787788040592592491980549139349782064909785292977668338190594830219452900780869604699712962662784959593612933615070348822686553476866745218058530291673712606388861 : Int) * 1099511627776 ≤ (1714122940221 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152351689207879974687090468956704360016422203010748526719785465078072436952310985961208478756918803626225425733621933439869069270024183257055840206038441792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G014082P00AtanPositive.hi) = N3.frac (1714122940221) 1099511627776 := root129_rup_cert (1714122940221 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082P00AtanValue.lo = N3.frac (1714122940219) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G014082P00AtanValue.hi = N3.frac (1714122940221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714122940219 : Int) * 1099511627776 = (1714122940219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082P00AtanPositive.lo) = q11EdgeS000G014082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714122940221 : Int) * 1099511627776 = (1714122940221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082P00AtanPositive.hi) = q11EdgeS000G014082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082P00 : EV := ⟨⟨((-126368895375 : Rat) / 274877906944), ((-505475581497 : Rat) / 1099511627776)⟩, ⟨((1689648694267 : Rat) / 2199023255552), ((1689648694269 : Rat) / 2199023255552)⟩, ⟨((1714122940219 : Rat) / 1099511627776), ((1714122940221 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G014082P00AtU_exact : edge q11EdgeS000G014082P00U q11EdgeS000G014082Y = q11EdgeS000G014082P00 := by
  refine q11Edge082_exact q11EdgeS000G014082P00U q11EdgeS000G014082Y q11EdgeS000G014082P00LogArgument q11EdgeS000G014082P00AtanArgument q11EdgeS000G014082P00LogValue q11EdgeS000G014082P00AtanValue q11EdgeS000G014082P00
    q11EdgeS000G014082P00LogArgument_exact q11EdgeS000G014082P00AtanArgument_exact q11EdgeS000G014082P00LogValue_exact q11EdgeS000G014082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P00U = N3.frac (10781752486589404609239) (5000618474289343805000) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (5000618474289343805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000618474289343804999 rfl
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (10781752486589404609239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781752486589404609239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082P00LogValue.lo = N3.frac (1689648694267) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G014082P00LogValue.hi = N3.frac (1689648694269) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689648694267 : Int) * (2199023255552 : Int) = (1689648694267 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.lo) = N3.frac (1689648694267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689648694269 : Int) * (2199023255552 : Int) = (1689648694269 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.hi) = N3.frac (1689648694269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082P00AtanValue.lo = N3.frac (1714122940219) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G014082P00AtanValue.hi = N3.frac (1714122940221) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689648694267 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509374561285 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509374561285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199295263421045604738580611072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781752486589404609239 : Int) * (-509374561285 : Int) * (2199295263421045604738580611072000 : Int) = (-1098390088547987163752094496542423 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1098390088547987163752094496542423) (2199295263421045604738580611072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (1714122940219 : Int) * (8590997122738459393510080512 : Int) = (341069828471386740989765625 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082P00AtanValue.lo) = N3.frac (341069828471386740989765625) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199295263421045604738580611072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199295263421045604738580611072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1098390088547987163752094496542423 : Int) * 8590997122738459393510080512 + (341069828471386740989765625 : Int) * 2199295263421045604738580611072000) * (2199295263421045604738580611072000 : Int) = (-1011076212459312158058714496542423 : Int) * 2199295263421045604738580611072000 * 8590997122738459393510080512 := rfl
  have hBridge57 : ((q11EdgeS000G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P00AtanValue.lo)) = N3.frac (-1011076212459312158058714496542423) (2199295263421045604738580611072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689648694269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509374561283 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509374561283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781752486589404609239 : Int) * (-509374561283 : Int) * (10996476317105228023692903055360000 : Int) = (-5491950442718372313787293673493637 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5491950442718372313787293673493637) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (1714122940221 : Int) * (8590997122738459393510080512 : Int) = (341069828471784693575859375 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082P00AtanValue.hi) = N3.frac (341069828471784693575859375) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5491950442718372313787293673493637 : Int) * 8590997122738459393510080512 + (341069828471784693575859375 : Int) * 10996476317105228023692903055360000) * (10996476317105228023692903055360000 : Int) = (-5055381062274487906010193673493637 : Int) * 10996476317105228023692903055360000 * 8590997122738459393510080512 := rfl
  have hBridge77 : ((q11EdgeS000G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P00AtanValue.hi)) = N3.frac (-5055381062274487906010193673493637) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199295263421045604738580611072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-505475581500 : Int) * 2199295263421045604738580611072000 ≤ (-1011076212459312158058714496542423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1217583316808617590836701798858752 rfl
  have hInt80 : (-1011076212459312158058714496542423 : Int) * 1099511627776 < ((-505475581500 : Int)+1) * 2199295263421045604738580611072000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981711946612428013901878812213247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P00AtanValue.lo))) = N3.frac (-505475581500) 1099511627776 := root129_rdn_cert (-505475581500 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-505475581497 : Int)-1) * 10996476317105228023692903055360000 < (-5055381062274487906010193673493637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8364356877961753691831003080818687 rfl
  have hInt84 : (-5055381062274487906010193673493637 : Int) * 1099511627776 ≤ (-505475581497 : Int) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2632119439143474331861899974541312 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P00AtanValue.hi))) = N3.frac (-505475581497) 1099511627776 := root129_rup_cert (-505475581497 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082P00.g.lo = N3.frac (-126368895375) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-505475581500 : Int) * 274877906944 = (-126368895375 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P00AtanValue.lo))) = q11EdgeS000G014082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082P00.g.hi = N3.frac (-505475581497) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-505475581497 : Int) * 1099511627776 = (-505475581497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P00AtanValue.hi))) = q11EdgeS000G014082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082P00.l.lo = N3.frac (1689648694267) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689648694267 : Int) * 2199023255552 = (1689648694267 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.lo) = q11EdgeS000G014082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082P00.l.hi = N3.frac (1689648694269) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689648694269 : Int) * 2199023255552 = (1689648694269 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P00LogValue.hi) = q11EdgeS000G014082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082P00.a.lo = N3.frac (1714122940219) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714122940219 : Int) * 1099511627776 = (1714122940219 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G014082P00AtanValue.lo = q11EdgeS000G014082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082P00.a.hi = N3.frac (1714122940221) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714122940221 : Int) * 1099511627776 = (1714122940221 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G014082P00AtanValue.hi = q11EdgeS000G014082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082P00_exact : edge (q11EdgeS000G014082X - pinnedEdge 0) q11EdgeS000G014082Y = q11EdgeS000G014082P00 := by
  rw [q11EdgeS000G014082P00U_exact]
  exact q11EdgeS000G014082P00AtU_exact

end Li2Lean.P0.Q11Data
end
