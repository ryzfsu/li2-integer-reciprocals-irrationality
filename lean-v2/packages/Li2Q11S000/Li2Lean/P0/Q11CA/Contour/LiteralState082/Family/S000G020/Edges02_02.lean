/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082P02U : Rat := ((9531196147942426185949 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082P02LogArgument : Rat := ((90876116809807563562688695792968379125030601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082P02AtanArgument : Rat := ((9531196147942426185949 : Rat) / 180046658550000000000)
theorem q11EdgeS000G020082P02U_exact : q11EdgeS000G020082X - pinnedEdge 2 = q11EdgeS000G020082P02U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 32 - (16 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (9531196147942426185949 : Int) * 5001236315068554005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G020082X - pinnedEdge 2) = N3.frac (9531196147942426185949) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082P02U = N3.frac (9531196147942426185949) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531196147942426185949 : Int) * 5001236315068554005000 = (9531196147942426185949 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X - pinnedEdge 2) = q11EdgeS000G020082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082P02LogArgument_exact : q11EdgeS000G020082P02U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082P02LogArgument := by
  have hBridge1 : q11EdgeS000G020082P02U = N3.frac (9531196147942426185949) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531196147942426185949 : Int) * (9531196147942426185949 : Int) * (25012364679160488783694082801601540025000000 : Int) = (90843700010552543274586195792968379125030601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082P02U * q11EdgeS000G020082P02U) = N3.frac (90843700010552543274586195792968379125030601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02U ^ 2) = (q11EdgeS000G020082P02U * q11EdgeS000G020082P02U) := pow_two q11EdgeS000G020082P02U
  have hBridge8 : (q11EdgeS000G020082P02U ^ 2) = N3.frac (90843700010552543274586195792968379125030601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90843700010552543274586195792968379125030601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (90876116809807563562688695792968379125030601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082P02U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (90876116809807563562688695792968379125030601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082P02LogArgument = N3.frac (90876116809807563562688695792968379125030601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90876116809807563562688695792968379125030601 : Int) * 25012364679160488783694082801601540025000000 = (90876116809807563562688695792968379125030601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082P02U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082P02AtanArgument_exact : q11EdgeS000G020082P02U / q11EdgeS000G020082Y = q11EdgeS000G020082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G020082P02U = N3.frac (9531196147942426185949) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531196147942426185949 : Int) * 1000247263013710801 * (180046658550000000000 : Int) = (9531196147942426185949 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082P02U / q11EdgeS000G020082Y) = N3.frac (9531196147942426185949) (180046658550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082P02AtanArgument = N3.frac (9531196147942426185949) (180046658550000000000) := rfl
  have hInt10 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531196147942426185949 : Int) * 180046658550000000000 = (9531196147942426185949 : Int) * 180046658550000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082P02U / q11EdgeS000G020082Y) = q11EdgeS000G020082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082P02LogK : Int := 2
def q11EdgeS000G020082P02LogDown : Rat := ((998699527225 : Rat) / 1099511627776)
def q11EdgeS000G020082P02LogUp : Rat := ((499349763613 : Rat) / 549755813888)
def q11EdgeS000G020082P02LogY : Rat := ((-100812100551 : Rat) / 2098211155001)
theorem q11EdgeS000G020082P02LogK_exact : logRed q11EdgeS000G020082P02LogArgument = q11EdgeS000G020082P02LogK := by
  have hBridge1 : q11EdgeS000G020082P02LogArgument = N3.frac (90876116809807563562688695792968379125030601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9513173812755050412338059361198431929670599 : Int) * 90876116809807563562688695792968379125030601 + (34563717014737967430919393026634402544186629 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082P02LogArgument.num = (90876116809807563562688695792968379125030601 : Int) ∧ q11EdgeS000G020082P02LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (-9513173812755050412338059361198431929670599) (34563717014737967430919393026634402544186629) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90876116809807563562688695792968379125030601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90876116809807563562688695792968379125030601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90876116809807563562688695792968379125030601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100049458716641955134776331206406160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90876116809807563562688695792968379125030601 : Int) * 1 * (100049458716641955134776331206406160100000000 : Int) = (90876116809807563562688695792968379125030601 : Int) * 25012364679160488783694082801601540025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082P02LogArgument / pow2z (2 : Int)) = N3.frac (90876116809807563562688695792968379125030601) (100049458716641955134776331206406160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100049458716641955134776331206406160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100049458716641955134776331206406160099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90876116809807563562688695792968379125030601 : Int) * 3 ≤ (4 : Int) * 100049458716641955134776331206406160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127569484437145129851039237446719503024908197 rfl
  have hBridge42 : (q11EdgeS000G020082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100049458716641955134776331206406160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100049458716641955134776331206406160099999999 rfl
  have hInt45 : (2 : Int) * 100049458716641955134776331206406160100000000 ≤ (90876116809807563562688695792968379125030601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72529432996138780418513424966092817175091803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G020082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G020082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90876116809807563562688695792968379125030601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G020082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G020082P02LogDown_exact : rdn (q11EdgeS000G020082P02LogArgument / pow2z q11EdgeS000G020082P02LogK) = q11EdgeS000G020082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P02LogArgument = N3.frac (90876116809807563562688695792968379125030601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100049458716641955134776331206406160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90876116809807563562688695792968379125030601 : Int) * 1 * (100049458716641955134776331206406160100000000 : Int) = (90876116809807563562688695792968379125030601 : Int) * 25012364679160488783694082801601540025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P02LogArgument / pow2z q11EdgeS000G020082P02LogK) = N3.frac (90876116809807563562688695792968379125030601) (100049458716641955134776331206406160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100049458716641955134776331206406160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998699527225 : Int) * 100049458716641955134776331206406160100000000 ≤ (90876116809807563562688695792968379125030601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85954581427650598523299643461036008821573376 rfl
  have hInt18 : (90876116809807563562688695792968379125030601 : Int) * 1099511627776 < ((998699527225 : Int)+1) * 100049458716641955134776331206406160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14094877288991356611476687745370151278426623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082P02LogArgument / pow2z q11EdgeS000G020082P02LogK)) = N3.frac (998699527225) 1099511627776 := root129_rdn_cert (998699527225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P02LogDown = N3.frac (998699527225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998699527225 : Int) * 1099511627776 = (998699527225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082P02LogArgument / pow2z q11EdgeS000G020082P02LogK)) = q11EdgeS000G020082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P02LogUp_exact : rup (q11EdgeS000G020082P02LogArgument / pow2z q11EdgeS000G020082P02LogK) = q11EdgeS000G020082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P02LogArgument = N3.frac (90876116809807563562688695792968379125030601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100049458716641955134776331206406160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90876116809807563562688695792968379125030601 : Int) * 1 * (100049458716641955134776331206406160100000000 : Int) = (90876116809807563562688695792968379125030601 : Int) * 25012364679160488783694082801601540025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P02LogArgument / pow2z q11EdgeS000G020082P02LogK) = N3.frac (90876116809807563562688695792968379125030601) (100049458716641955134776331206406160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100049458716641955134776331206406160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998699527226 : Int)-1) * 100049458716641955134776331206406160100000000 < (90876116809807563562688695792968379125030601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85954581427650598523299643461036008821573375 rfl
  have hInt18 : (90876116809807563562688695792968379125030601 : Int) * 1099511627776 ≤ (998699527226 : Int) * 100049458716641955134776331206406160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14094877288991356611476687745370151278426624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082P02LogArgument / pow2z q11EdgeS000G020082P02LogK)) = N3.frac (998699527226) 1099511627776 := root129_rup_cert (998699527226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P02LogUp = N3.frac (499349763613) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998699527226 : Int) * 549755813888 = (499349763613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082P02LogArgument / pow2z q11EdgeS000G020082P02LogK)) = q11EdgeS000G020082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P02LogY_exact : logCoordinate q11EdgeS000G020082P02LogDown = q11EdgeS000G020082P02LogY := by
  have hBridge1 : q11EdgeS000G020082P02LogDown = N3.frac (998699527225) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998699527225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100812100551 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082P02LogDown - (1 : Rat)) = N3.frac (-100812100551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998699527225 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098211155001 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082P02LogDown + (1 : Rat)) = N3.frac (2098211155001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100812100551 : Int) * 1099511627776 * (2098211155001 : Int) = (-100812100551 : Int) * 1099511627776 * (2098211155001 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082P02LogDown - (1 : Rat)) / (q11EdgeS000G020082P02LogDown + (1 : Rat))) = N3.frac (-100812100551) (2098211155001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082P02LogDown = ((q11EdgeS000G020082P02LogDown - (1 : Rat)) / (q11EdgeS000G020082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082P02LogDown = N3.frac (-100812100551) (2098211155001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt23 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100812100551 : Int) * 2098211155001 = (-100812100551 : Int) * 2098211155001 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082P02LogDown = q11EdgeS000G020082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082P02LogH0 : Rat := ((637216727072487950896739750630510809368415101527738000613500013088891386779548904100690296707928416959804961841103323430376012 : Rat) / 636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385)
def q11EdgeS000G020082P02LogH1 : Rat := ((144829281316124602975636142332260500634580536341629507548604746468642639047247994989112914564066365281 : Rat) / 433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155)
def q11EdgeS000G020082P02LogH2 : Rat := ((6581163597482248343514778486277548381401749521470789816458405302456633166432 : Rat) / 32851551047886360453102742620537608003219193810204882593486121715862143050385)
def q11EdgeS000G020082P02LogH3 : Rat := ((213584628153110761038397686544116097760033106995671 : Rat) / 1492407735964944589094980121694349072317268585740077)
def q11EdgeS000G020082P02LogH4 : Rat := ((48518858277234479330942420 : Rat) / 435846515046092414283690099)
def q11EdgeS000G020082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P02LogP1 : Rat := ((10163079617504934503601 : Rat) / 4402490050970630447310001)
def q11EdgeS000G020082P02LogP2 : Rat := ((103288187311744245812189631254560788281967201 : Rat) / 19381918648895384273960780801225312627496994620001)
def q11EdgeS000G020082P02LogP3 : Rat := ((1049726071197019738919004738938618980208314195644076383256698390801 : Rat) / 85328704020484053124942188624773007800569334571960734009054861599641930001)
def q11EdgeS000G020082P02LogP4 : Rat := ((10668449638145965012431293821975151050085382586062024849417814799322191832934278439774401 : Rat) / 375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001)
def q11EdgeS000G020082P02LogP5 : Rat := ((108424303067819151010865134772586793457736098830885569589625086082410024322600136876299743088729020943362118001 : Rat) / 1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001)
def q11EdgeS000G020082P02LogP6 : Rat := ((1101924824550730553928602041196547215137660773570540953792185248563983184550210282938010405766647600704040871593951169405822921421601 : Rat) / 7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001)
theorem q11EdgeS000G020082P02LogH6_exact : hsum (q11EdgeS000G020082P02LogY ^ 2) 6 0 = q11EdgeS000G020082P02LogH6 := by
  have hBridge1 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt2 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge6 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge8 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082P02LogH5_exact : hsum (q11EdgeS000G020082P02LogY ^ 2) 5 1 = q11EdgeS000G020082P02LogH5 := by
  have hBridge1 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt2 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge6 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge8 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10163079617504934503601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4402490050970630447310001 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH6)) = q11EdgeS000G020082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 5 0 q11EdgeS000G020082P02LogH6 q11EdgeS000G020082P02LogH5 q11EdgeS000G020082P02LogH6_exact hBridge32
theorem q11EdgeS000G020082P02LogH4_exact : hsum (q11EdgeS000G020082P02LogY ^ 2) 4 2 = q11EdgeS000G020082P02LogH4 := by
  have hBridge1 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt2 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge6 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge8 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P02LogH4 = N3.frac (48518858277234479330942420) (435846515046092414283690099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48427390560676934920410011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10163079617504934503601 : Int) * (1 : Int) * (48427390560676934920410011 : Int) = (10163079617504934503601 : Int) * 4402490050970630447310001 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH5) = N3.frac (10163079617504934503601) (48427390560676934920410011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48427390560676934920410011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435846515046092414283690099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48427390560676934920410011 + (10163079617504934503601 : Int) * 9) * (435846515046092414283690099 : Int) = (48518858277234479330942420 : Int) * 9 * 48427390560676934920410011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH5)) = N3.frac (48518858277234479330942420) (435846515046092414283690099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435846515046092414283690099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435846515046092414283690099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48518858277234479330942420 : Int) * 435846515046092414283690099 = (48518858277234479330942420 : Int) * 435846515046092414283690099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH5)) = q11EdgeS000G020082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 4 1 q11EdgeS000G020082P02LogH5 q11EdgeS000G020082P02LogH4 q11EdgeS000G020082P02LogH5_exact hBridge32
theorem q11EdgeS000G020082P02LogH3_exact : hsum (q11EdgeS000G020082P02LogY ^ 2) 3 3 = q11EdgeS000G020082P02LogH3 := by
  have hBridge1 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt2 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge6 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge8 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P02LogH3 = N3.frac (213584628153110761038397686544116097760033106995671) (1492407735964944589094980121694349072317268585740077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P02LogH4 = N3.frac (48518858277234479330942420) (435846515046092414283690099) := rfl
  have hInt19 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435846515046092414283690099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213201105137849227013568588813478438902466940820011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10163079617504934503601 : Int) * (48518858277234479330942420 : Int) * (213201105137849227013568588813478438902466940820011 : Int) = (54789002180219146404156818662522693938023739380 : Int) * 4402490050970630447310001 * 435846515046092414283690099 := rfl
  have hBridge23 : ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH4) = N3.frac (54789002180219146404156818662522693938023739380) (213201105137849227013568588813478438902466940820011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213201105137849227013568588813478438902466940820011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1492407735964944589094980121694349072317268585740077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213201105137849227013568588813478438902466940820011 + (54789002180219146404156818662522693938023739380 : Int) * 7) * (1492407735964944589094980121694349072317268585740077 : Int) = (213584628153110761038397686544116097760033106995671 : Int) * 7 * 213201105137849227013568588813478438902466940820011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH4)) = N3.frac (213584628153110761038397686544116097760033106995671) (1492407735964944589094980121694349072317268585740077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1492407735964944589094980121694349072317268585740077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1492407735964944589094980121694349072317268585740077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213584628153110761038397686544116097760033106995671 : Int) * 1492407735964944589094980121694349072317268585740077 = (213584628153110761038397686544116097760033106995671 : Int) * 1492407735964944589094980121694349072317268585740077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH4)) = q11EdgeS000G020082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 3 2 q11EdgeS000G020082P02LogH4 q11EdgeS000G020082P02LogH3 q11EdgeS000G020082P02LogH4_exact hBridge32
theorem q11EdgeS000G020082P02LogH2_exact : hsum (q11EdgeS000G020082P02LogY ^ 2) 2 4 = q11EdgeS000G020082P02LogH2 := by
  have hBridge1 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt2 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge6 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge8 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P02LogH2 = N3.frac (6581163597482248343514778486277548381401749521470789816458405302456633166432) (32851551047886360453102742620537608003219193810204882593486121715862143050385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P02LogH3 = N3.frac (213584628153110761038397686544116097760033106995671) (1492407735964944589094980121694349072317268585740077) := rfl
  have hInt19 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1492407735964944589094980121694349072317268585740077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6570310209577272090620548524107521600643838762040976518697224343172428610077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10163079617504934503601 : Int) * (213584628153110761038397686544116097760033106995671 : Int) * (6570310209577272090620548524107521600643838762040976518697224343172428610077 : Int) = (2170677580995250578845992434005356151582151885962659552236191856840911271 : Int) * 4402490050970630447310001 * 1492407735964944589094980121694349072317268585740077 := rfl
  have hBridge23 : ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH3) = N3.frac (2170677580995250578845992434005356151582151885962659552236191856840911271) (6570310209577272090620548524107521600643838762040976518697224343172428610077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6570310209577272090620548524107521600643838762040976518697224343172428610077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32851551047886360453102742620537608003219193810204882593486121715862143050385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6570310209577272090620548524107521600643838762040976518697224343172428610077 + (2170677580995250578845992434005356151582151885962659552236191856840911271 : Int) * 5) * (32851551047886360453102742620537608003219193810204882593486121715862143050385 : Int) = (6581163597482248343514778486277548381401749521470789816458405302456633166432 : Int) * 5 * 6570310209577272090620548524107521600643838762040976518697224343172428610077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH3)) = N3.frac (6581163597482248343514778486277548381401749521470789816458405302456633166432) (32851551047886360453102742620537608003219193810204882593486121715862143050385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32851551047886360453102742620537608003219193810204882593486121715862143050385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32851551047886360453102742620537608003219193810204882593486121715862143050385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6581163597482248343514778486277548381401749521470789816458405302456633166432 : Int) * 32851551047886360453102742620537608003219193810204882593486121715862143050385 = (6581163597482248343514778486277548381401749521470789816458405302456633166432 : Int) * 32851551047886360453102742620537608003219193810204882593486121715862143050385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH3)) = q11EdgeS000G020082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 2 3 q11EdgeS000G020082P02LogH3 q11EdgeS000G020082P02LogH2 q11EdgeS000G020082P02LogH3_exact hBridge32
theorem q11EdgeS000G020082P02LogH1_exact : hsum (q11EdgeS000G020082P02LogY ^ 2) 1 5 = q11EdgeS000G020082P02LogH1 := by
  have hBridge1 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt2 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge6 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge8 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P02LogH1 = N3.frac (144829281316124602975636142332260500634580536341629507548604746468642639047247994989112914564066365281) (433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P02LogH2 = N3.frac (6581163597482248343514778486277548381401749521470789816458405302456633166432) (32851551047886360453102742620537608003219193810204882593486121715862143050385) := rfl
  have hInt19 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32851551047886360453102742620537608003219193810204882593486121715862143050385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144628626647273491113935586142821802118493541870033286624825597320827289369223581286662116279857400385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10163079617504934503601 : Int) * (6581163597482248343514778486277548381401749521470789816458405302456633166432 : Int) * (144628626647273491113935586142821802118493541870033286624825597320827289369223581286662116279857400385 : Int) = (66884889617037287233518729812899505362331490532073641259716382605116559341471234150266094736321632 : Int) * 4402490050970630447310001 * 32851551047886360453102742620537608003219193810204882593486121715862143050385 := rfl
  have hBridge23 : ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH2) = N3.frac (66884889617037287233518729812899505362331490532073641259716382605116559341471234150266094736321632) (144628626647273491113935586142821802118493541870033286624825597320827289369223581286662116279857400385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144628626647273491113935586142821802118493541870033286624825597320827289369223581286662116279857400385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144628626647273491113935586142821802118493541870033286624825597320827289369223581286662116279857400385 + (66884889617037287233518729812899505362331490532073641259716382605116559341471234150266094736321632 : Int) * 3) * (433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155 : Int) = (144829281316124602975636142332260500634580536341629507548604746468642639047247994989112914564066365281 : Int) * 3 * 144628626647273491113935586142821802118493541870033286624825597320827289369223581286662116279857400385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH2)) = N3.frac (144829281316124602975636142332260500634580536341629507548604746468642639047247994989112914564066365281) (433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144829281316124602975636142332260500634580536341629507548604746468642639047247994989112914564066365281 : Int) * 433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155 = (144829281316124602975636142332260500634580536341629507548604746468642639047247994989112914564066365281 : Int) * 433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH2)) = q11EdgeS000G020082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 1 4 q11EdgeS000G020082P02LogH2 q11EdgeS000G020082P02LogH1 q11EdgeS000G020082P02LogH2_exact hBridge32
theorem q11EdgeS000G020082P02LogH0_exact : hsum (q11EdgeS000G020082P02LogY ^ 2) 0 6 = q11EdgeS000G020082P02LogH0 := by
  have hBridge1 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt2 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge6 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge8 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P02LogH0 = N3.frac (637216727072487950896739750630510809368415101527738000613500013088891386779548904100690296707928416959804961841103323430376012) (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P02LogH1 = N3.frac (144829281316124602975636142332260500634580536341629507548604746468642639047247994989112914564066365281) (433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155) := rfl
  have hInt19 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10163079617504934503601 : Int) * (144829281316124602975636142332260500634580536341629507548604746468642639047247994989112914564066365281 : Int) * (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 : Int) = (490637172320598062400717395368691192853085184178228088448496523856807851532156975492518794950831860845784250280727358625627 : Int) * 4402490050970630447310001 * 433885879941820473341806758428465406355480625610099859874476791962481868107670743859986348839572201155 := rfl
  have hBridge23 : ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH1) = N3.frac (490637172320598062400717395368691192853085184178228088448496523856807851532156975492518794950831860845784250280727358625627) (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 + (490637172320598062400717395368691192853085184178228088448496523856807851532156975492518794950831860845784250280727358625627 : Int) * 1) * (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 : Int) = (637216727072487950896739750630510809368415101527738000613500013088891386779548904100690296707928416959804961841103323430376012 : Int) * 1 * 636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH1)) = N3.frac (637216727072487950896739750630510809368415101527738000613500013088891386779548904100690296707928416959804961841103323430376012) (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (637216727072487950896739750630510809368415101527738000613500013088891386779548904100690296707928416959804961841103323430376012 : Int) * 636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 = (637216727072487950896739750630510809368415101527738000613500013088891386779548904100690296707928416959804961841103323430376012 : Int) * 636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P02LogY ^ 2) * q11EdgeS000G020082P02LogH1)) = q11EdgeS000G020082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 0 5 q11EdgeS000G020082P02LogH1 q11EdgeS000G020082P02LogH0 q11EdgeS000G020082P02LogH1_exact hBridge32
theorem q11EdgeS000G020082P02LogP0_exact : (q11EdgeS000G020082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P02LogP0 := by
  have hBridge1 : q11EdgeS000G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082P02LogP1_exact : (q11EdgeS000G020082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P02LogP1 := by
  have hBridge1 : q11EdgeS000G020082P02LogP1 = N3.frac (10163079617504934503601) (4402490050970630447310001) := rfl
  have hBridge2 : q11EdgeS000G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt4 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge8 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge10 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10163079617504934503601 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 1 * 4402490050970630447310001 := rfl
  have hBridge15 : (q11EdgeS000G020082P02LogP0 * (q11EdgeS000G020082P02LogY ^ 2)) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10163079617504934503601 : Int) * 4402490050970630447310001 = (10163079617504934503601 : Int) * 4402490050970630447310001 := rfl
  have hBridge19 : (q11EdgeS000G020082P02LogP0 * (q11EdgeS000G020082P02LogY ^ 2)) = q11EdgeS000G020082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 0 q11EdgeS000G020082P02LogP0 q11EdgeS000G020082P02LogP1 q11EdgeS000G020082P02LogP0_exact hBridge19
theorem q11EdgeS000G020082P02LogP2_exact : (q11EdgeS000G020082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P02LogP2 := by
  have hBridge1 : q11EdgeS000G020082P02LogP2 = N3.frac (103288187311744245812189631254560788281967201) (19381918648895384273960780801225312627496994620001) := rfl
  have hBridge2 : q11EdgeS000G020082P02LogP1 = N3.frac (10163079617504934503601) (4402490050970630447310001) := rfl
  have hBridge3 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt4 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge8 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge10 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge9.trans hBridge8
  have hInt11 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19381918648895384273960780801225312627496994620001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10163079617504934503601 : Int) * (10163079617504934503601 : Int) * (19381918648895384273960780801225312627496994620001 : Int) = (103288187311744245812189631254560788281967201 : Int) * 4402490050970630447310001 * 4402490050970630447310001 := rfl
  have hBridge15 : (q11EdgeS000G020082P02LogP1 * (q11EdgeS000G020082P02LogY ^ 2)) = N3.frac (103288187311744245812189631254560788281967201) (19381918648895384273960780801225312627496994620001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19381918648895384273960780801225312627496994620001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19381918648895384273960780801225312627496994620001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103288187311744245812189631254560788281967201 : Int) * 19381918648895384273960780801225312627496994620001 = (103288187311744245812189631254560788281967201 : Int) * 19381918648895384273960780801225312627496994620001 := rfl
  have hBridge19 : (q11EdgeS000G020082P02LogP1 * (q11EdgeS000G020082P02LogY ^ 2)) = q11EdgeS000G020082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 1 q11EdgeS000G020082P02LogP1 q11EdgeS000G020082P02LogP2 q11EdgeS000G020082P02LogP1_exact hBridge19
theorem q11EdgeS000G020082P02LogP3_exact : (q11EdgeS000G020082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P02LogP3 := by
  have hBridge1 : q11EdgeS000G020082P02LogP3 = N3.frac (1049726071197019738919004738938618980208314195644076383256698390801) (85328704020484053124942188624773007800569334571960734009054861599641930001) := rfl
  have hBridge2 : q11EdgeS000G020082P02LogP2 = N3.frac (103288187311744245812189631254560788281967201) (19381918648895384273960780801225312627496994620001) := rfl
  have hBridge3 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt4 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge8 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge10 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge9.trans hBridge8
  have hInt11 : (19381918648895384273960780801225312627496994620001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85328704020484053124942188624773007800569334571960734009054861599641930001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103288187311744245812189631254560788281967201 : Int) * (10163079617504934503601 : Int) * (85328704020484053124942188624773007800569334571960734009054861599641930001 : Int) = (1049726071197019738919004738938618980208314195644076383256698390801 : Int) * 19381918648895384273960780801225312627496994620001 * 4402490050970630447310001 := rfl
  have hBridge15 : (q11EdgeS000G020082P02LogP2 * (q11EdgeS000G020082P02LogY ^ 2)) = N3.frac (1049726071197019738919004738938618980208314195644076383256698390801) (85328704020484053124942188624773007800569334571960734009054861599641930001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85328704020484053124942188624773007800569334571960734009054861599641930001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85328704020484053124942188624773007800569334571960734009054861599641930001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1049726071197019738919004738938618980208314195644076383256698390801 : Int) * 85328704020484053124942188624773007800569334571960734009054861599641930001 = (1049726071197019738919004738938618980208314195644076383256698390801 : Int) * 85328704020484053124942188624773007800569334571960734009054861599641930001 := rfl
  have hBridge19 : (q11EdgeS000G020082P02LogP2 * (q11EdgeS000G020082P02LogY ^ 2)) = q11EdgeS000G020082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 2 q11EdgeS000G020082P02LogP2 q11EdgeS000G020082P02LogP3 q11EdgeS000G020082P02LogP2_exact hBridge19
theorem q11EdgeS000G020082P02LogP4_exact : (q11EdgeS000G020082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P02LogP4 := by
  have hBridge1 : q11EdgeS000G020082P02LogP4 = N3.frac (10668449638145965012431293821975151050085382586062024849417814799322191832934278439774401) (375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001) := rfl
  have hBridge2 : q11EdgeS000G020082P02LogP3 = N3.frac (1049726071197019738919004738938618980208314195644076383256698390801) (85328704020484053124942188624773007800569334571960734009054861599641930001) := rfl
  have hBridge3 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt4 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge8 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge10 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge9.trans hBridge8
  have hInt11 : (85328704020484053124942188624773007800569334571960734009054861599641930001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1049726071197019738919004738938618980208314195644076383256698390801 : Int) * (10163079617504934503601 : Int) * (375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001 : Int) = (10668449638145965012431293821975151050085382586062024849417814799322191832934278439774401 : Int) * 85328704020484053124942188624773007800569334571960734009054861599641930001 * 4402490050970630447310001 := rfl
  have hBridge15 : (q11EdgeS000G020082P02LogP3 * (q11EdgeS000G020082P02LogY ^ 2)) = N3.frac (10668449638145965012431293821975151050085382586062024849417814799322191832934278439774401) (375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10668449638145965012431293821975151050085382586062024849417814799322191832934278439774401 : Int) * 375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001 = (10668449638145965012431293821975151050085382586062024849417814799322191832934278439774401 : Int) * 375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001 := rfl
  have hBridge19 : (q11EdgeS000G020082P02LogP3 * (q11EdgeS000G020082P02LogY ^ 2)) = q11EdgeS000G020082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 3 q11EdgeS000G020082P02LogP3 q11EdgeS000G020082P02LogP4 q11EdgeS000G020082P02LogP3_exact hBridge19
theorem q11EdgeS000G020082P02LogP5_exact : (q11EdgeS000G020082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P02LogP5 := by
  have hBridge1 : q11EdgeS000G020082P02LogP5 = N3.frac (108424303067819151010865134772586793457736098830885569589625086082410024322600136876299743088729020943362118001) (1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001) := rfl
  have hBridge2 : q11EdgeS000G020082P02LogP4 = N3.frac (10668449638145965012431293821975151050085382586062024849417814799322191832934278439774401) (375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001) := rfl
  have hBridge3 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt4 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge8 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge10 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge9.trans hBridge8
  have hInt11 : (375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10668449638145965012431293821975151050085382586062024849417814799322191832934278439774401 : Int) * (10163079617504934503601 : Int) * (1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001 : Int) = (108424303067819151010865134772586793457736098830885569589625086082410024322600136876299743088729020943362118001 : Int) * 375658770512398678218014509461874810697385823039047497726819733300850102257723587757563938389240001 * 4402490050970630447310001 := rfl
  have hBridge15 : (q11EdgeS000G020082P02LogP4 * (q11EdgeS000G020082P02LogY ^ 2)) = N3.frac (108424303067819151010865134772586793457736098830885569589625086082410024322600136876299743088729020943362118001) (1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108424303067819151010865134772586793457736098830885569589625086082410024322600136876299743088729020943362118001 : Int) * 1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001 = (108424303067819151010865134772586793457736098830885569589625086082410024322600136876299743088729020943362118001 : Int) * 1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001 := rfl
  have hBridge19 : (q11EdgeS000G020082P02LogP4 * (q11EdgeS000G020082P02LogY ^ 2)) = q11EdgeS000G020082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 4 q11EdgeS000G020082P02LogP4 q11EdgeS000G020082P02LogP5 q11EdgeS000G020082P02LogP4_exact hBridge19
theorem q11EdgeS000G020082P02LogP6_exact : (q11EdgeS000G020082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P02LogP6 := by
  have hBridge1 : q11EdgeS000G020082P02LogP6 = N3.frac (1101924824550730553928602041196547215137660773570540953792185248563983184550210282938010405766647600704040871593951169405822921421601) (7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001) := rfl
  have hBridge2 : q11EdgeS000G020082P02LogP5 = N3.frac (108424303067819151010865134772586793457736098830885569589625086082410024322600136876299743088729020943362118001) (1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001) := rfl
  have hBridge3 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hInt4 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge8 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge10 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge9.trans hBridge8
  have hInt11 : (1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108424303067819151010865134772586793457736098830885569589625086082410024322600136876299743088729020943362118001 : Int) * (10163079617504934503601 : Int) * (7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001 : Int) = (1101924824550730553928602041196547215137660773570540953792185248563983184550210282938010405766647600704040871593951169405822921421601 : Int) * 1653833999740694422946335151260109397858602639853402006558575367701388516696147395130383838735006714542751110625513236550001 * 4402490050970630447310001 := rfl
  have hBridge15 : (q11EdgeS000G020082P02LogP5 * (q11EdgeS000G020082P02LogY ^ 2)) = N3.frac (1101924824550730553928602041196547215137660773570540953792185248563983184550210282938010405766647600704040871593951169405822921421601) (7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1101924824550730553928602041196547215137660773570540953792185248563983184550210282938010405766647600704040871593951169405822921421601 : Int) * 7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001 = (1101924824550730553928602041196547215137660773570540953792185248563983184550210282938010405766647600704040871593951169405822921421601 : Int) * 7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001 := rfl
  have hBridge19 : (q11EdgeS000G020082P02LogP5 * (q11EdgeS000G020082P02LogY ^ 2)) = q11EdgeS000G020082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02LogY ^ 2) 5 q11EdgeS000G020082P02LogP5 q11EdgeS000G020082P02LogP6 q11EdgeS000G020082P02LogP5_exact hBridge19
def q11EdgeS000G020082P02LogPositive : QI := ⟨((1418509566919 : Rat) / 1099511627776), ((1418509566921 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082P02LogPositive_exact : logPos q11EdgeS000G020082P02LogArgument q11EdgeS000G020082P02LogK = q11EdgeS000G020082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082P02LogArgument q11EdgeS000G020082P02LogK q11EdgeS000G020082P02LogDown q11EdgeS000G020082P02LogUp q11EdgeS000G020082P02LogY q11EdgeS000G020082P02LogH0 q11EdgeS000G020082P02LogP6 q11EdgeS000G020082P02LogPositive
    q11EdgeS000G020082P02LogDown_exact q11EdgeS000G020082P02LogUp_exact q11EdgeS000G020082P02LogY_exact q11EdgeS000G020082P02LogH0_exact q11EdgeS000G020082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P02LogDown = N3.frac (998699527225) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G020082P02LogUp = N3.frac (499349763613) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G020082P02LogY = N3.frac (-100812100551) (2098211155001) := rfl
  have hBridge7 : q11EdgeS000G020082P02LogH0 = N3.frac (637216727072487950896739750630510809368415101527738000613500013088891386779548904100690296707928416959804961841103323430376012) (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385) := rfl
  have hBridge8 : q11EdgeS000G020082P02LogP6 = N3.frac (1101924824550730553928602041196547215137660773570540953792185248563983184550210282938010405766647600704040871593951169405822921421601) (7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998699527225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998699527224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098211155001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098211155000 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100812100551 : Int) * 1 < (0 : Int) * 2098211155001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100812100550 rfl
  have hBridge16 : q11EdgeS000G020082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082P02LogY) = N3.frac (100812100551) (2098211155001) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100812100551) (2098211155001))
  have hInt18 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100812100551 : Int) * (637216727072487950896739750630510809368415101527738000613500013088891386779548904100690296707928416959804961841103323430376012 : Int) * (1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 : Int) = (-64239156762410779171538078358641721362541056018721197033431863007557134585137716190620646420229703849462111538474026326443340769482382612 : Int) * 2098211155001 * 636726089900167352834339033235142118175562016343559772525051516565034578928016747125197777912977585098959177590822596071750385 := rfl
  have hBridge22 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0) = N3.frac (-64239156762410779171538078358641721362541056018721197033431863007557134585137716190620646420229703849462111538474026326443340769482382612) (1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64239156762410779171538078358641721362541056018721197033431863007557134585137716190620646420229703849462111538474026326443340769482382612 : Int) * (1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 : Int) = (-128478313524821558343076156717283442725082112037442394066863726015114269170275432381241292840459407698924223076948052652886681538964765224 : Int) * 1 * 1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) = N3.frac (-128478313524821558343076156717283442725082112037442394066863726015114269170275432381241292840459407698924223076948052652886681538964765224) (1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15277049674124019374974929142372578220831525284500850806980833111666157525470191853177836833474857419007061452152128034988222039622090538888505440262380695015001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100812100551 : Int) * (1101924824550730553928602041196547215137660773570540953792185248563983184550210282938010405766647600704040871593951169405822921421601 : Int) * (15277049674124019374974929142372578220831525284500850806980833111666157525470191853177836833474857419007061452152128034988222039622090538888505440262380695015001 : Int) = (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151 : Int) * 2098211155001 * 7280987729815371412056530492976299942671188870196517289086015079534295732209400801439179953589284124768401666431594027685831479432013937324183860001 := rfl
  have hBridge32 : ((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) = N3.frac (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151) (15277049674124019374974929142372578220831525284500850806980833111666157525470191853177836833474857419007061452152128034988222039622090538888505440262380695015001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098211155001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100812100551 : Int) * (-100812100551 : Int) * (4402490050970630447310001 : Int) = (10163079617504934503601 : Int) * 2098211155001 * 2098211155001 := rfl
  have hBridge37 : (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) = N3.frac (10163079617504934503601) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082P02LogY ^ 2) = (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogY) := pow_two q11EdgeS000G020082P02LogY
  have hBridge39 : (q11EdgeS000G020082P02LogY ^ 2) = N3.frac (10163079617504934503601) (4402490050970630447310001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4402490050970630447310001 - (10163079617504934503601 : Int) * 1) * (4402490050970630447310001 : Int) = (4392326971353125512806400 : Int) * 1 * 4402490050970630447310001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2)) = N3.frac (4392326971353125512806400) (4402490050970630447310001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15277049674124019374974929142372578220831525284500850806980833111666157525470191853177836833474857419007061452152128034988222039622090538888505440262380695015001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4402490050970630447310001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15241782843225794139171463354230569634248484681334350720123717498433991585319896953105904852076108887716884990056127752990852415771383393292057324552114824806400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4392326971353125512806400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151 : Int) * 4402490050970630447310001 * (15241782843225794139171463354230569634248484681334350720123717498433991585319896953105904852076108887716884990056127752990852415771383393292057324552114824806400 : Int) = (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151 : Int) * 15277049674124019374974929142372578220831525284500850806980833111666157525470191853177836833474857419007061452152128034988222039622090538888505440262380695015001 * (4392326971353125512806400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))) = N3.frac (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151) (15241782843225794139171463354230569634248484681334350720123717498433991585319896953105904852076108887716884990056127752990852415771383393292057324552114824806400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15241782843225794139171463354230569634248484681334350720123717498433991585319896953105904852076108887716884990056127752990852415771383393292057324552114824806400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7620891421612897069585731677115284817124242340667175360061858749216995792659948476552952426038054443858442495028063876495426207885691696646028662276057412403200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151 : Int) * (7620891421612897069585731677115284817124242340667175360061858749216995792659948476552952426038054443858442495028063876495426207885691696646028662276057412403200 : Int) = (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151 : Int) * 1 * 15241782843225794139171463354230569634248484681334350720123717498433991585319896953105904852076108887716884990056127752990852415771383393292057324552114824806400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2)))) = N3.frac (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151) (7620891421612897069585731677115284817124242340667175360061858749216995792659948476552952426038054443858442495028063876495426207885691696646028662276057412403200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G020082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G020082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G020082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499349763613 : Int) * 1099511627776 - (998699527225 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G020082P02LogUp - q11EdgeS000G020082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998699527225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998699527225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998699527225 : Int) = (1 : Int) * 1099511627776 * (998699527225 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082P02LogUp - q11EdgeS000G020082P02LogDown) / q11EdgeS000G020082P02LogDown) = N3.frac (1) (998699527225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7620891421612897069585731677115284817124242340667175360061858749216995792659948476552952426038054443858442495028063876495426207885691696646028662276057412403200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128478313524821558343076156717283442725082112037442394066863726015114269170275432381241292840459407698924223076948052652886681538964765224 : Int) * 7620891421612897069585731677115284817124242340667175360061858749216995792659948476552952426038054443858442495028063876495426207885691696646028662276057412403200 - (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151 : Int) * 1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385) * (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 : Int) = (-56431876172903686455776180721478677390853239664696155257466849821390112255653093575808525052233771470919789295586825108103765145016260188114232219306512542428987 : Int) * 1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 * 7620891421612897069585731677115284817124242340667175360061858749216995792659948476552952426038054443858442495028063876495426207885691696646028662276057412403200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))))) = N3.frac (-56431876172903686455776180721478677390853239664696155257466849821390112255653093575808525052233771470919789295586825108103765145016260188114232219306512542428987) (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-56431876172903686455776180721478677390853239664696155257466849821390112255653093575808525052233771470919789295586825108103765145016260188114232219306512542428987 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400) * (11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 : Int) = (14439728389220086762707006497595948416215256517666208753886208926834902594364362159501430353697516715401746351154513566857170869517528548842655396986033558828946754459091080177 : Int) * 586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))))) + ((q11EdgeS000G020082P02LogK : Rat) * L2.lo)) = N3.frac (14439728389220086762707006497595948416215256517666208753886208926834902594364362159501430353697516715401746351154513566857170869517528548842655396986033558828946754459091080177) (11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7620891421612897069585731677115284817124242340667175360061858749216995792659948476552952426038054443858442495028063876495426207885691696646028662276057412403200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128478313524821558343076156717283442725082112037442394066863726015114269170275432381241292840459407698924223076948052652886681538964765224 : Int) * 7620891421612897069585731677115284817124242340667175360061858749216995792659948476552952426038054443858442495028063876495426207885691696646028662276057412403200 + (111087356212251282003158157051970162206476887212121817925161224036251201157948988751740864726031588164358666739143084933523855279255011875402151 : Int) * 1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385) * (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 : Int) = (-56431876172903669348323324034781248904497053661291175460026219154630151780824591993123546728089503702826621486722247796869087316981180425440519214034683730497733 : Int) * 1335985784508700702173731193938725269399527613204524989137669168778947887984057715423832175945347386097510902895788955881396660778616425385 * 7620891421612897069585731677115284817124242340667175360061858749216995792659948476552952426038054443858442495028063876495426207885691696646028662276057412403200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))))) = N3.frac (-56431876172903669348323324034781248904497053661291175460026219154630151780824591993123546728089503702826621486722247796869087316981180425440519214034683730497733) (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998699527225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-56431876172903669348323324034781248904497053661291175460026219154630151780824591993123546728089503702826621486722247796869087316981180425440519214034683730497733 : Int) * 998699527225 + (1 : Int) * 586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400) * (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 : Int) = (-56431876172316096586479020885388515557859039354987199968794232201663900842295508044868335284160227903819616312281503410827144762190413268924908237455407011500229 : Int) * 586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 * 998699527225 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))))) + ((q11EdgeS000G020082P02LogUp - q11EdgeS000G020082P02LogDown) / q11EdgeS000G020082P02LogDown)) = N3.frac (-56431876172316096586479020885388515557859039354987199968794232201663900842295508044868335284160227903819616312281503410827144762190413268924908237455407011500229) (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56431876172316096586479020885388515557859039354987199968794232201663900842295508044868335284160227903819616312281503410827144762190413268924908237455407011500229 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400) * (11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 : Int) = (14439728389231294150067975604556598821750199201610619252515011244267095519222591067626728035890188980120552191778658732903901302544036284212711923510872999216906166347032685583 : Int) * 586808639464193074358101339137876930918566660231372502724763123689708676034816032694577336804930192177100072117160918490147818007198260641744206995256420755046400 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))))) + ((q11EdgeS000G020082P02LogUp - q11EdgeS000G020082P02LogDown) / q11EdgeS000G020082P02LogDown)) + ((q11EdgeS000G020082P02LogK : Rat) * L2.hi)) = N3.frac (14439728389231294150067975604556598821750199201610619252515011244267095519222591067626728035890188980120552191778658732903901302544036284212711923510872999216906166347032685583) (11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418509566919 : Int) * 11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 ≤ (14439728389220086762707006497595948416215256517666208753886208926834902594364362159501430353697516715401746351154513566857170869517528548842655396986033558828946754459091080177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212404651664545975489327697207085709588208939652900339403463891556684025947513179957474344974998365234640026748509477340744425584160760233966120431435910947419966855396196352 rfl
  have hInt115 : (14439728389220086762707006497595948416215256517666208753886208926834902594364362159501430353697516715401746351154513566857170869517528548842655396986033558828946754459091080177 : Int) * 1099511627776 < ((1418509566919 : Int)+1) * 11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10980081910381372953765229705172463906625907351991625240521369858018142711166745256142099492399311025350307027488110824671657498686435946952622300346007417052580033144603803647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))))) + ((q11EdgeS000G020082P02LogK : Rat) * L2.lo))) = N3.frac (1418509566919) 1099511627776 := root129_rdn_cert (1418509566919 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418509566921 : Int)-1) * 11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 < (14439728389231294150067975604556598821750199201610619252515011244267095519222591067626728035890188980120552191778658732903901302544036284212711923510872999216906166347032685583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1342570809993938729388549664226886563955180292106626796670133458123578090098461856082911147863273718199572301074274474981212774699865261506111297664162498877739832841137553407 rfl
  have hInt119 : (14439728389231294150067975604556598821750199201610619252515011244267095519222591067626728035890188980120552191778658732903901302544036284212711923510872999216906166347032685583 : Int) * 1099511627776 ≤ (1418509566921 : Int) * 11192486562045918929254557402379549616214116291644525579924833749574826737114258436099573837374309390584947054236620302012401924270596707186588420777443328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9849915752051980199866007738152663052258935999537898783254700291451248647015796580016662689511035672385374753162345827031189149570731445680477123113280829122260167158862446592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))))) + ((q11EdgeS000G020082P02LogUp - q11EdgeS000G020082P02LogDown) / q11EdgeS000G020082P02LogDown)) + ((q11EdgeS000G020082P02LogK : Rat) * L2.hi))) = N3.frac (1418509566921) 1099511627776 := root129_rup_cert (1418509566921 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082P02LogPositive.lo = N3.frac (1418509566919) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G020082P02LogPositive.hi = N3.frac (1418509566921) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418509566919 : Int) * 1099511627776 = (1418509566919 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))))) + ((q11EdgeS000G020082P02LogK : Rat) * L2.lo))) = q11EdgeS000G020082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418509566921 : Int) * 1099511627776 = (1418509566921 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082P02LogY * q11EdgeS000G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P02LogY) * q11EdgeS000G020082P02LogP6) / ((1 : Rat) - (q11EdgeS000G020082P02LogY ^ 2))))) + ((q11EdgeS000G020082P02LogUp - q11EdgeS000G020082P02LogDown) / q11EdgeS000G020082P02LogDown)) + ((q11EdgeS000G020082P02LogK : Rat) * L2.hi))) = q11EdgeS000G020082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082P02LogValue : QI := ⟨((1418509566919 : Rat) / 1099511627776), ((1418509566921 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082P02LogValue_exact : logI q11EdgeS000G020082P02LogArgument = q11EdgeS000G020082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082P02LogArgument q11EdgeS000G020082P02LogK q11EdgeS000G020082P02LogPositive q11EdgeS000G020082P02LogValue q11EdgeS000G020082P02LogK_exact q11EdgeS000G020082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P02LogArgument = N3.frac (90876116809807563562688695792968379125030601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (90876116809807563562688695792968379125030601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90876116809807563562688695792968379125030600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P02LogPositive.lo = N3.frac (1418509566919) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G020082P02LogPositive.hi = N3.frac (1418509566921) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G020082P02LogValue.lo = N3.frac (1418509566919) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G020082P02LogValue.hi = N3.frac (1418509566921) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418509566919 : Int) * 1099511627776 = (1418509566919 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G020082P02LogPositive.lo = q11EdgeS000G020082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418509566921 : Int) * 1099511627776 = (1418509566921 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G020082P02LogPositive.hi = q11EdgeS000G020082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082P02AtanMagnitude : Rat := ((9531196147942426185949 : Rat) / 180046658550000000000)
def q11EdgeS000G020082P02AtanReduced : Rat := ((180046658550000000000 : Rat) / 9531196147942426185949)
def q11EdgeS000G020082P02AtanRatio : Rat := ((180046658550000000000 : Rat) / 9531196147942426185949)
def q11EdgeS000G020082P02AtanDown : Rat := ((10385023639 : Rat) / 549755813888)
def q11EdgeS000G020082P02AtanUp : Rat := ((20770047279 : Rat) / 1099511627776)
def q11EdgeS000G020082P02AtanIndex : Nat := 0
theorem q11EdgeS000G020082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082P02AtanArgument = q11EdgeS000G020082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082P02AtanArgument = N3.frac (9531196147942426185949) (180046658550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (0 : Int) * 180046658550000000000 ≤ (9531196147942426185949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531196147942426185949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082P02AtanMagnitude = N3.frac (9531196147942426185949) (180046658550000000000) := rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531196147942426185949 : Int) * 180046658550000000000 = (9531196147942426185949 : Int) * 180046658550000000000 := rfl
  have hBridge11 : q11EdgeS000G020082P02AtanArgument = q11EdgeS000G020082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082P02AtanMagnitude = q11EdgeS000G020082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G020082P02AtanMagnitude = N3.frac (9531196147942426185949) (180046658550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (1 : Int) * 180046658550000000000 < (9531196147942426185949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9351149489392426185948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 180046658550000000000 * (9531196147942426185949 : Int) = (180046658550000000000 : Int) * 1 * (9531196147942426185949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082P02AtanMagnitude) = N3.frac (180046658550000000000) (9531196147942426185949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082P02AtanReduced = N3.frac (180046658550000000000) (9531196147942426185949) := rfl
  have hInt14 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (180046658550000000000 : Int) * 9531196147942426185949 = (180046658550000000000 : Int) * 9531196147942426185949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082P02AtanMagnitude) = q11EdgeS000G020082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082P02AtanIndex_exact : atIdx q11EdgeS000G020082P02AtanReduced = q11EdgeS000G020082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G020082P02AtanReduced = N3.frac (180046658550000000000) (9531196147942426185949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531196147942426185949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531196147942426185948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (180046658550000000000 : Int) * 8 < (1 : Int) * 9531196147942426185949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8090822879542426185948 rfl
  have hBridge13 : q11EdgeS000G020082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082P02AtanIndex]
theorem q11EdgeS000G020082P02AtanRatio_exact : (q11EdgeS000G020082P02AtanReduced - (q11EdgeS000G020082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082P02AtanReduced * ((q11EdgeS000G020082P02AtanIndex : Rat) / 4)) = q11EdgeS000G020082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G020082P02AtanReduced = N3.frac (180046658550000000000) (9531196147942426185949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((180046658550000000000 : Int) * 1 - (0 : Int) * 9531196147942426185949) * (9531196147942426185949 : Int) = (180046658550000000000 : Int) * 9531196147942426185949 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082P02AtanReduced - ((q11EdgeS000G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (180046658550000000000) (9531196147942426185949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180046658550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531196147942426185949 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082P02AtanReduced * ((q11EdgeS000G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082P02AtanReduced * ((q11EdgeS000G020082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (180046658550000000000 : Int) * 1 * (9531196147942426185949 : Int) = (180046658550000000000 : Int) * 9531196147942426185949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P02AtanReduced - ((q11EdgeS000G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P02AtanReduced * ((q11EdgeS000G020082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180046658550000000000) (9531196147942426185949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082P02AtanRatio = N3.frac (180046658550000000000) (9531196147942426185949) := rfl
  have hInt35 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531196147942426185949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (180046658550000000000 : Int) * 9531196147942426185949 = (180046658550000000000 : Int) * 9531196147942426185949 := rfl
  have hBridge38 : ((q11EdgeS000G020082P02AtanReduced - ((q11EdgeS000G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P02AtanReduced * ((q11EdgeS000G020082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082P02AtanDown_exact : rdn q11EdgeS000G020082P02AtanRatio = q11EdgeS000G020082P02AtanDown := by
  have hBridge1 : q11EdgeS000G020082P02AtanRatio = N3.frac (180046658550000000000) (9531196147942426185949) := rfl
  have hInt2 : 0 < (9531196147942426185949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20770047278 : Int) * 9531196147942426185949 ≤ (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9284493580614050703178 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 < ((20770047278 : Int)+1) * 9531196147942426185949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246702567328375482770 rfl
  have hBridge5 : (rdn q11EdgeS000G020082P02AtanRatio) = N3.frac (20770047278) 1099511627776 := root129_rdn_cert (20770047278 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20770047278 : Int) * 549755813888 = (10385023639 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082P02AtanRatio) = q11EdgeS000G020082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082P02AtanUp_exact : rup q11EdgeS000G020082P02AtanRatio = q11EdgeS000G020082P02AtanUp := by
  have hBridge1 : q11EdgeS000G020082P02AtanRatio = N3.frac (180046658550000000000) (9531196147942426185949) := rfl
  have hInt2 : 0 < (9531196147942426185949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20770047279 : Int)-1) * 9531196147942426185949 < (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9284493580614050703177 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 ≤ (20770047279 : Int) * 9531196147942426185949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246702567328375482771 rfl
  have hBridge5 : (rup q11EdgeS000G020082P02AtanRatio) = N3.frac (20770047279) 1099511627776 := root129_rup_cert (20770047279 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P02AtanUp = N3.frac (20770047279) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20770047279 : Int) * 1099511627776 = (20770047279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082P02AtanRatio) = q11EdgeS000G020082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082P02AtanH0 : Rat := ((8736749781444366931237041572401958512081737459932233861716257431942276466450683469403871570405098695735976534583473691477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G020082P02AtanH1 : Rat := ((9634909962586241638113853419786160600612507044676332508128822721696180447275373990571018496675323 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G020082P02AtanH2 : Rat := ((19126765824313732140658831495162359569706629837301176518555285699449544117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G020082P02AtanH3 : Rat := ((9040532277635480766146928260458691382754381479199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G020082P02AtanH4 : Rat := ((3323575365496386931221095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G020082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P02AtanP1 : Rat := ((107848715982588802321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G020082P02AtanP2 : Rat := ((11631345539093105372898489476617214987041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G020082P02AtanP3 : Rat := ((1254425681541003562465898408359166050370444911002187725722161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G020082P02AtanP4 : Rat := ((135288199049781082048448222757842743478970901865734731885456584101260021797935681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G020082P02AtanP5 : Rat := ((14590658555115780202724152235695268552491358213273444678577534335633158362080247853931888863981515601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G020082P02AtanP6 : Rat := ((1573583790509611285832106154966319171777991463625175939691115597563965109528898966139018712388981470889177404868966509921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G020082P02AtanH6_exact : hsum (-q11EdgeS000G020082P02AtanDown ^ 2) 6 0 = q11EdgeS000G020082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge8 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (-107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082P02AtanH5_exact : hsum (-q11EdgeS000G020082P02AtanDown ^ 2) 5 1 = q11EdgeS000G020082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge8 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (-107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-107848715982588802321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH6)) = q11EdgeS000G020082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P02AtanDown ^ 2) 5 0 q11EdgeS000G020082P02AtanH6 q11EdgeS000G020082P02AtanH5 q11EdgeS000G020082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e106dcdc97bd073 : q11EdgeS000G020082P02AtanH4 = N3.frac (3323575365496386931221095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanH4_exact : hsum (-q11EdgeS000G020082P02AtanDown ^ 2) 4 2 = q11EdgeS000G020082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge8 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (-107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P02AtanH4 = N3.frac (3323575365496386931221095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4e106dcdc97bd073
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-107848715982588802321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-107848715982588802321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH5) = N3.frac (-107848715982588802321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-107848715982588802321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323575365496386931221095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH5)) = N3.frac (3323575365496386931221095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323575365496386931221095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323575365496386931221095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH5)) = q11EdgeS000G020082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P02AtanDown ^ 2) 4 1 q11EdgeS000G020082P02AtanH5 q11EdgeS000G020082P02AtanH4 q11EdgeS000G020082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_74f31228298eb975 : q11EdgeS000G020082P02AtanH3 = N3.frac (9040532277635480766146928260458691382754381479199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanH3_exact : hsum (-q11EdgeS000G020082P02AtanDown ^ 2) 3 3 = q11EdgeS000G020082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge8 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (-107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P02AtanH3 = N3.frac (9040532277635480766146928260458691382754381479199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_74f31228298eb975
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P02AtanH4 = N3.frac (3323575365496386931221095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4e106dcdc97bd073
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-107848715982588802321 : Int) * (3323575365496386931221095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-358443335640148605481663139044257338100161495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH4) = N3.frac (-358443335640148605481663139044257338100161495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-358443335640148605481663139044257338100161495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040532277635480766146928260458691382754381479199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH4)) = N3.frac (9040532277635480766146928260458691382754381479199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040532277635480766146928260458691382754381479199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040532277635480766146928260458691382754381479199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH4)) = q11EdgeS000G020082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P02AtanDown ^ 2) 3 2 q11EdgeS000G020082P02AtanH4 q11EdgeS000G020082P02AtanH3 q11EdgeS000G020082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f74b24c94367149 : q11EdgeS000G020082P02AtanH2 = N3.frac (19126765824313732140658831495162359569706629837301176518555285699449544117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanH2_exact : hsum (-q11EdgeS000G020082P02AtanDown ^ 2) 2 4 = q11EdgeS000G020082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge8 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (-107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P02AtanH2 = N3.frac (19126765824313732140658831495162359569706629837301176518555285699449544117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f74b24c94367149
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P02AtanH3 = N3.frac (9040532277635480766146928260458691382754381479199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_74f31228298eb975
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-107848715982588802321 : Int) * (9040532277635480766146928260458691382754381479199 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-975009797942135622062351013910996897568846711027002471046289784420879 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH3) = N3.frac (-975009797942135622062351013910996897568846711027002471046289784420879) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-975009797942135622062351013910996897568846711027002471046289784420879 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126765824313732140658831495162359569706629837301176518555285699449544117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH3)) = N3.frac (19126765824313732140658831495162359569706629837301176518555285699449544117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126765824313732140658831495162359569706629837301176518555285699449544117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126765824313732140658831495162359569706629837301176518555285699449544117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH3)) = q11EdgeS000G020082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P02AtanDown ^ 2) 2 3 q11EdgeS000G020082P02AtanH3 q11EdgeS000G020082P02AtanH2 q11EdgeS000G020082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_228763765cce9b81 : q11EdgeS000G020082P02AtanH1 = N3.frac (9634909962586241638113853419786160600612507044676332508128822721696180447275373990571018496675323) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanH1_exact : hsum (-q11EdgeS000G020082P02AtanDown ^ 2) 1 5 = q11EdgeS000G020082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge8 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (-107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P02AtanH1 = N3.frac (9634909962586241638113853419786160600612507044676332508128822721696180447275373990571018496675323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_228763765cce9b81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P02AtanH2 = N3.frac (19126765824313732140658831495162359569706629837301176518555285699449544117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f74b24c94367149
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-107848715982588802321 : Int) * (19126765824313732140658831495162359569706629837301176518555285699449544117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2062797135051897691810918595998353942663749549971981280681407345474956149000365977892481495557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH2) = N3.frac (-2062797135051897691810918595998353942663749549971981280681407345474956149000365977892481495557) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2062797135051897691810918595998353942663749549971981280681407345474956149000365977892481495557 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634909962586241638113853419786160600612507044676332508128822721696180447275373990571018496675323 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH2)) = N3.frac (9634909962586241638113853419786160600612507044676332508128822721696180447275373990571018496675323) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634909962586241638113853419786160600612507044676332508128822721696180447275373990571018496675323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634909962586241638113853419786160600612507044676332508128822721696180447275373990571018496675323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH2)) = q11EdgeS000G020082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P02AtanDown ^ 2) 1 4 q11EdgeS000G020082P02AtanH2 q11EdgeS000G020082P02AtanH1 q11EdgeS000G020082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4690026b708b60ca : q11EdgeS000G020082P02AtanH0 = N3.frac (8736749781444366931237041572401958512081737459932233861716257431942276466450683469403871570405098695735976534583473691477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanH0_exact : hsum (-q11EdgeS000G020082P02AtanDown ^ 2) 0 6 = q11EdgeS000G020082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge8 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (-107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P02AtanH0 = N3.frac (8736749781444366931237041572401958512081737459932233861716257431942276466450683469403871570405098695735976534583473691477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4690026b708b60ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P02AtanH1 = N3.frac (9634909962586241638113853419786160600612507044676332508128822721696180447275373990571018496675323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_228763765cce9b81
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-107848715982588802321 : Int) * (9634909962586241638113853419786160600612507044676332508128822721696180447275373990571018496675323 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1039112668072778877958360205889285332745520686183591367956113383254793596537955783356114278180196769301288546965824683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH1) = N3.frac (-1039112668072778877958360205889285332745520686183591367956113383254793596537955783356114278180196769301288546965824683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1039112668072778877958360205889285332745520686183591367956113383254793596537955783356114278180196769301288546965824683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736749781444366931237041572401958512081737459932233861716257431942276466450683469403871570405098695735976534583473691477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH1)) = N3.frac (8736749781444366931237041572401958512081737459932233861716257431942276466450683469403871570405098695735976534583473691477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736749781444366931237041572401958512081737459932233861716257431942276466450683469403871570405098695735976534583473691477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736749781444366931237041572401958512081737459932233861716257431942276466450683469403871570405098695735976534583473691477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P02AtanDown ^ 2)) * q11EdgeS000G020082P02AtanH1)) = q11EdgeS000G020082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P02AtanDown ^ 2) 0 5 q11EdgeS000G020082P02AtanH1 q11EdgeS000G020082P02AtanH0 q11EdgeS000G020082P02AtanH1_exact hBridge33
theorem q11EdgeS000G020082P02AtanP0_exact : (q11EdgeS000G020082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58c1c9bafa614cb0 : q11EdgeS000G020082P02AtanP1 = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanP1_exact : (q11EdgeS000G020082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G020082P02AtanP1 = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58c1c9bafa614cb0
  have hBridge2 : q11EdgeS000G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge10 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (107848715982588802321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P02AtanP0 * (q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107848715982588802321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (107848715982588802321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P02AtanP0 * (q11EdgeS000G020082P02AtanDown ^ 2)) = q11EdgeS000G020082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02AtanDown ^ 2) 0 q11EdgeS000G020082P02AtanP0 q11EdgeS000G020082P02AtanP1 q11EdgeS000G020082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15e9b08741d4020c : q11EdgeS000G020082P02AtanP2 = N3.frac (11631345539093105372898489476617214987041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanP2_exact : (q11EdgeS000G020082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G020082P02AtanP2 = N3.frac (11631345539093105372898489476617214987041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15e9b08741d4020c
  have hBridge2 : q11EdgeS000G020082P02AtanP1 = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58c1c9bafa614cb0
  have hBridge3 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge10 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107848715982588802321 : Int) * (107848715982588802321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11631345539093105372898489476617214987041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P02AtanP1 * (q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (11631345539093105372898489476617214987041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11631345539093105372898489476617214987041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11631345539093105372898489476617214987041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P02AtanP1 * (q11EdgeS000G020082P02AtanDown ^ 2)) = q11EdgeS000G020082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02AtanDown ^ 2) 1 q11EdgeS000G020082P02AtanP1 q11EdgeS000G020082P02AtanP2 q11EdgeS000G020082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a98289cb0f188177 : q11EdgeS000G020082P02AtanP3 = N3.frac (1254425681541003562465898408359166050370444911002187725722161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanP3_exact : (q11EdgeS000G020082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G020082P02AtanP3 = N3.frac (1254425681541003562465898408359166050370444911002187725722161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a98289cb0f188177
  have hBridge2 : q11EdgeS000G020082P02AtanP2 = N3.frac (11631345539093105372898489476617214987041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15e9b08741d4020c
  have hBridge3 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge10 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11631345539093105372898489476617214987041 : Int) * (107848715982588802321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1254425681541003562465898408359166050370444911002187725722161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P02AtanP2 * (q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (1254425681541003562465898408359166050370444911002187725722161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1254425681541003562465898408359166050370444911002187725722161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1254425681541003562465898408359166050370444911002187725722161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P02AtanP2 * (q11EdgeS000G020082P02AtanDown ^ 2)) = q11EdgeS000G020082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02AtanDown ^ 2) 2 q11EdgeS000G020082P02AtanP2 q11EdgeS000G020082P02AtanP3 q11EdgeS000G020082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_613dc2f47849606a : q11EdgeS000G020082P02AtanP4 = N3.frac (135288199049781082048448222757842743478970901865734731885456584101260021797935681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanP4_exact : (q11EdgeS000G020082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G020082P02AtanP4 = N3.frac (135288199049781082048448222757842743478970901865734731885456584101260021797935681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_613dc2f47849606a
  have hBridge2 : q11EdgeS000G020082P02AtanP3 = N3.frac (1254425681541003562465898408359166050370444911002187725722161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a98289cb0f188177
  have hBridge3 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge10 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1254425681541003562465898408359166050370444911002187725722161 : Int) * (107848715982588802321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (135288199049781082048448222757842743478970901865734731885456584101260021797935681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P02AtanP3 * (q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (135288199049781082048448222757842743478970901865734731885456584101260021797935681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135288199049781082048448222757842743478970901865734731885456584101260021797935681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (135288199049781082048448222757842743478970901865734731885456584101260021797935681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P02AtanP3 * (q11EdgeS000G020082P02AtanDown ^ 2)) = q11EdgeS000G020082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02AtanDown ^ 2) 3 q11EdgeS000G020082P02AtanP3 q11EdgeS000G020082P02AtanP4 q11EdgeS000G020082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ccd95d45afbd9f6 : q11EdgeS000G020082P02AtanP5 = N3.frac (14590658555115780202724152235695268552491358213273444678577534335633158362080247853931888863981515601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanP5_exact : (q11EdgeS000G020082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G020082P02AtanP5 = N3.frac (14590658555115780202724152235695268552491358213273444678577534335633158362080247853931888863981515601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4ccd95d45afbd9f6
  have hBridge2 : q11EdgeS000G020082P02AtanP4 = N3.frac (135288199049781082048448222757842743478970901865734731885456584101260021797935681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_613dc2f47849606a
  have hBridge3 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge10 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135288199049781082048448222757842743478970901865734731885456584101260021797935681 : Int) * (107848715982588802321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (14590658555115780202724152235695268552491358213273444678577534335633158362080247853931888863981515601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P02AtanP4 * (q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (14590658555115780202724152235695268552491358213273444678577534335633158362080247853931888863981515601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14590658555115780202724152235695268552491358213273444678577534335633158362080247853931888863981515601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (14590658555115780202724152235695268552491358213273444678577534335633158362080247853931888863981515601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P02AtanP4 * (q11EdgeS000G020082P02AtanDown ^ 2)) = q11EdgeS000G020082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02AtanDown ^ 2) 4 q11EdgeS000G020082P02AtanP4 q11EdgeS000G020082P02AtanP5 q11EdgeS000G020082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2b41ddf6b6630c0 : q11EdgeS000G020082P02AtanP6 = N3.frac (1573583790509611285832106154966319171777991463625175939691115597563965109528898966139018712388981470889177404868966509921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanP6_exact : (q11EdgeS000G020082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G020082P02AtanP6 = N3.frac (1573583790509611285832106154966319171777991463625175939691115597563965109528898966139018712388981470889177404868966509921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f2b41ddf6b6630c0
  have hBridge2 : q11EdgeS000G020082P02AtanP5 = N3.frac (14590658555115780202724152235695268552491358213273444678577534335633158362080247853931888863981515601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4ccd95d45afbd9f6
  have hBridge3 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10385023639 : Int) * (10385023639 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (107848715982588802321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P02AtanDown ^ 2) = (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanDown) := pow_two q11EdgeS000G020082P02AtanDown
  have hBridge10 : (q11EdgeS000G020082P02AtanDown ^ 2) = N3.frac (107848715982588802321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14590658555115780202724152235695268552491358213273444678577534335633158362080247853931888863981515601 : Int) * (107848715982588802321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1573583790509611285832106154966319171777991463625175939691115597563965109528898966139018712388981470889177404868966509921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P02AtanP5 * (q11EdgeS000G020082P02AtanDown ^ 2)) = N3.frac (1573583790509611285832106154966319171777991463625175939691115597563965109528898966139018712388981470889177404868966509921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1573583790509611285832106154966319171777991463625175939691115597563965109528898966139018712388981470889177404868966509921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1573583790509611285832106154966319171777991463625175939691115597563965109528898966139018712388981470889177404868966509921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P02AtanP5 * (q11EdgeS000G020082P02AtanDown ^ 2)) = q11EdgeS000G020082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P02AtanDown ^ 2) 5 q11EdgeS000G020082P02AtanP5 q11EdgeS000G020082P02AtanP6 q11EdgeS000G020082P02AtanP5_exact hBridge19
def q11EdgeS000G020082P02AtanSeries : QI := ⟨((356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Rat) / (45045 * 2 ^ 507)), ((356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G020082P02AtanShifted : QI := ⟨((356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Rat) / (45045 * 2 ^ 507)), ((356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G020082P02AtanPositive : QI := ⟨((558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221 : Rat) / (859165191650390625 * 2 ^ 507)), ((558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G020082P02AtanValue : QI := ⟨((1706341248909 : Rat) / 1099511627776), ((1706341248911 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f0c55c6769b39761 : q11EdgeS000G020082P02AtanSeries.lo = N3.frac (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa0cdf8dfbb0598c : q11EdgeS000G020082P02AtanSeries.hi = N3.frac (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanSeries_exact : atser q11EdgeS000G020082P02AtanRatio = q11EdgeS000G020082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082P02AtanRatio q11EdgeS000G020082P02AtanDown q11EdgeS000G020082P02AtanUp q11EdgeS000G020082P02AtanH0 q11EdgeS000G020082P02AtanP6 q11EdgeS000G020082P02AtanSeries
    q11EdgeS000G020082P02AtanDown_exact q11EdgeS000G020082P02AtanUp_exact q11EdgeS000G020082P02AtanH0_exact q11EdgeS000G020082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P02AtanDown = N3.frac (10385023639) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082P02AtanUp = N3.frac (20770047279) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P02AtanH0 = N3.frac (8736749781444366931237041572401958512081737459932233861716257431942276466450683469403871570405098695735976534583473691477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4690026b708b60ca
  have hBridge7 : q11EdgeS000G020082P02AtanP6 = N3.frac (1573583790509611285832106154966319171777991463625175939691115597563965109528898966139018712388981470889177404868966509921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f2b41ddf6b6630c0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10385023639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10385023639 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10385023639 : Int) * (8736749781444366931237041572401958512081737459932233861716257431942276466450683469403871570405098695735976534583473691477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (90731353008327834144286564241820069157866110621588063991999590541329974787563738257465739496777002761346184814398675304723237824803 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanH0) = N3.frac (90731353008327834144286564241820069157866110621588063991999590541329974787563738257465739496777002761346184814398675304723237824803) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10385023639 : Int) * (1573583790509611285832106154966319171777991463625175939691115597563965109528898966139018712388981470889177404868966509921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (16341704862389537060067608204482621847733343009687660769226273838983388477028839916996369888422914738317097698828890903028913022519 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanP6) = N3.frac (16341704862389537060067608204482621847733343009687660769226273838983388477028839916996369888422914738317097698828890903028913022519) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16341704862389537060067608204482621847733343009687660769226273838983388477028839916996369888422914738317097698828890903028913022519 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (16341704862389537060067608204482621847733343009687660769226273838983388477028839916996369888422914738317097698828890903028913022519 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanP6) / (13 : Rat)) = N3.frac (16341704862389537060067608204482621847733343009687660769226273838983388477028839916996369888422914738317097698828890903028913022519) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((90731353008327834144286564241820069157866110621588063991999590541329974787563738257465739496777002761346184814398675304723237824803 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (16341704862389537060067608204482621847733343009687660769226273838983388477028839916996369888422914738317097698828890903028913022519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanH0) - ((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanP6) / (13 : Rat))) = N3.frac (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((90731353008327834144286564241820069157866110621588063991999590541329974787563738257465739496777002761346184814398675304723237824803 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (16341704862389537060067608204482621847733343009687660769226273838983388477028839916996369888422914738317097698828890903028913022519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (356484294726095176331855051490040597819921821505708737724282877813175422148509123598094311021856885172794801488201544947415731703861497203384746023515799151 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanH0) + ((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanP6) / (13 : Rat))) = N3.frac (356484294726095176331855051490040597819921821505708737724282877813175422148509123598094311021856885172794801488201544947415731703861497203384746023515799151) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20770047279 : Int) * 549755813888 - (10385023639 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G020082P02AtanUp - q11EdgeS000G020082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((356484294726095176331855051490040597819921821505708737724282877813175422148509123598094311021856885172794801488201544947415731703861497203384746023515799151 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanH0) + ((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P02AtanUp - q11EdgeS000G020082P02AtanDown)) = N3.frac (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082P02AtanSeries.lo = N3.frac (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0c55c6769b39761
  have hBridge52 : q11EdgeS000G020082P02AtanSeries.hi = N3.frac (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa0cdf8dfbb0598c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanH0) - ((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanP6) / (13 : Rat))) = q11EdgeS000G020082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanH0) + ((q11EdgeS000G020082P02AtanDown * q11EdgeS000G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P02AtanUp - q11EdgeS000G020082P02AtanDown)) = q11EdgeS000G020082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_995ef1dfaf4b5728 : q11EdgeS000G020082P02AtanShifted.lo = N3.frac (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eff570be171ccdb0 : q11EdgeS000G020082P02AtanShifted.hi = N3.frac (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanShifted_exact : atanS q11EdgeS000G020082P02AtanReduced = q11EdgeS000G020082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082P02AtanReduced q11EdgeS000G020082P02AtanRatio q11EdgeS000G020082P02AtanIndex q11EdgeS000G020082P02AtanSeries q11EdgeS000G020082P02AtanShifted
    q11EdgeS000G020082P02AtanIndex_exact q11EdgeS000G020082P02AtanRatio_exact q11EdgeS000G020082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P02AtanSeries.lo = N3.frac (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0c55c6769b39761
  have hBridge5 : q11EdgeS000G020082P02AtanSeries.hi = N3.frac (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa0cdf8dfbb0598c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082P02AtanSeries.lo) = N3.frac (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082P02AtanSeries.hi) = N3.frac (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082P02AtanShifted.lo = N3.frac (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_995ef1dfaf4b5728
  have hBridge17 : q11EdgeS000G020082P02AtanShifted.hi = N3.frac (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eff570be171ccdb0
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082P02AtanSeries.lo) = q11EdgeS000G020082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082P02AtanSeries.hi) = q11EdgeS000G020082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9f5791abc1f58108 : q11EdgeS000G020082P02AtanPositive.lo = N3.frac (558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fae11bc8cca97c5f : q11EdgeS000G020082P02AtanPositive.hi = N3.frac (558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P02AtanPositive_exact : atanP q11EdgeS000G020082P02AtanMagnitude = q11EdgeS000G020082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082P02AtanMagnitude q11EdgeS000G020082P02AtanReduced q11EdgeS000G020082P02AtanShifted q11EdgeS000G020082P02AtanPositive
    q11EdgeS000G020082P02AtanReduced_exact q11EdgeS000G020082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P02AtanMagnitude = N3.frac (9531196147942426185949) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (1 : Int) * 180046658550000000000 < (9531196147942426185949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9351149489392426185948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082P02AtanShifted.lo = N3.frac (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_995ef1dfaf4b5728
  have hBridge24 : q11EdgeS000G020082P02AtanShifted.hi = N3.frac (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eff570be171ccdb0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (356484294743260601557561090316039627021097746339991648287801386784177707945179639952481071563643895477054444535185725136913261162885600482739426298371980911 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P02AtanShifted.hi) = N3.frac (558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (356484294726095176331741803475344238328095552980851673154878085746118286659378385520390156139711075312170016644874774148279194216808612989426755656269742481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P02AtanShifted.lo) = N3.frac (558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082P02AtanPositive.lo = N3.frac (558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f5791abc1f58108
  have hBridge46 : q11EdgeS000G020082P02AtanPositive.hi = N3.frac (558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fae11bc8cca97c5f
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P02AtanShifted.hi) = q11EdgeS000G020082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P02AtanShifted.lo) = q11EdgeS000G020082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082P02AtanValue_exact : atanI q11EdgeS000G020082P02AtanArgument = q11EdgeS000G020082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082P02AtanArgument q11EdgeS000G020082P02AtanMagnitude q11EdgeS000G020082P02AtanPositive q11EdgeS000G020082P02AtanValue
    q11EdgeS000G020082P02AtanMagnitude_exact q11EdgeS000G020082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P02AtanArgument = N3.frac (9531196147942426185949) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (0 : Int) * 180046658550000000000 ≤ (9531196147942426185949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531196147942426185949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P02AtanPositive.lo = N3.frac (558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f5791abc1f58108
  have hBridge10 : q11EdgeS000G020082P02AtanPositive.hi = N3.frac (558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fae11bc8cca97c5f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706341248909 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18454248673218429621784117408763165606470481682087114383060406926549486381897272494611812127713834656974156374424516772837738222585425255453378533878865742201263275114496 rfl
  have hInt13 : (558663809159968861938626074854882629353496098623139845768138122393737263668274659641009035901874769485967481474725079263843157475005559571044033085522749854901517815726221 : Int) * 1099511627776 < ((1706341248909 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 341530809756180277738431043464281765574190262858952566872493449704042180754451763942685310208273354695715518153226712227675424182466839222298534369596334257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G020082P02AtanPositive.lo) = N3.frac (1706341248909) 1099511627776 := root129_rdn_cert (1706341248909 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706341248911 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18454250654632200470682327931489810066457596260822063120903694843075624314913383943973774490312196181507807469227194431744274175095523078423712721356607210190240871350271 rfl
  have hInt17 : (558663809160296266443787116305337564111400884475401264407747391178356132066728508758758454874151913001987364529991573571443284675808431108603984735905979286993341345087347 : Int) * 1099511627776 ≤ (1706341248911 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 341530807774766506889532832941555121114203148280217618134650161787516042821435652493323347845674993171181867058424034568768888229956741399328200182118592789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G020082P02AtanPositive.hi) = N3.frac (1706341248911) 1099511627776 := root129_rup_cert (1706341248911 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082P02AtanValue.lo = N3.frac (1706341248909) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082P02AtanValue.hi = N3.frac (1706341248911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706341248909 : Int) * 1099511627776 = (1706341248909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082P02AtanPositive.lo) = q11EdgeS000G020082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706341248911 : Int) * 1099511627776 = (1706341248911 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082P02AtanPositive.hi) = q11EdgeS000G020082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082P02 : EV := ⟨⟨((-341154994093 : Rat) / 549755813888), ((-682309988183 : Rat) / 1099511627776)⟩, ⟨((1418509566919 : Rat) / 2199023255552), ((1418509566921 : Rat) / 2199023255552)⟩, ⟨((1706341248909 : Rat) / 1099511627776), ((1706341248911 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082P02AtU_exact : edge q11EdgeS000G020082P02U q11EdgeS000G020082Y = q11EdgeS000G020082P02 := by
  refine q11Edge082_exact q11EdgeS000G020082P02U q11EdgeS000G020082Y q11EdgeS000G020082P02LogArgument q11EdgeS000G020082P02AtanArgument q11EdgeS000G020082P02LogValue q11EdgeS000G020082P02AtanValue q11EdgeS000G020082P02
    q11EdgeS000G020082P02LogArgument_exact q11EdgeS000G020082P02AtanArgument_exact q11EdgeS000G020082P02LogValue_exact q11EdgeS000G020082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P02U = N3.frac (9531196147942426185949) (5001236315068554005000) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (5001236315068554005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001236315068554004999 rfl
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (9531196147942426185949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531196147942426185949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082P02LogValue.lo = N3.frac (1418509566919) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G020082P02LogValue.hi = N3.frac (1418509566921) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418509566919 : Int) * (2199023255552 : Int) = (1418509566919 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.lo) = N3.frac (1418509566919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418509566921 : Int) * (2199023255552 : Int) = (1418509566921 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.hi) = N3.frac (1418509566921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082P02AtanValue.lo = N3.frac (1706341248909) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082P02AtanValue.hi = N3.frac (1706341248911) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418509566919 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780513688633 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780513688633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531196147942426185949 : Int) * (-780513688633 : Int) * (10997834963346939622136228085760000 : Int) = (-7439229062515183835710383545617717 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7439229062515183835710383545617717) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1706341248909 : Int) * (8592058565114796579793928192 : Int) = (480032875331405129721796875 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082P02AtanValue.lo) = N3.frac (480032875331405129721796875) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7439229062515183835710383545617717 : Int) * 8592058565114796579793928192 + (480032875331405129721796875 : Int) * 10997834963346939622136228085760000) * (10997834963346939622136228085760000 : Int) = (-6824786982090985269666483545617717 : Int) * 10997834963346939622136228085760000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P02AtanValue.lo)) = N3.frac (-6824786982090985269666483545617717) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418509566921 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780513688631 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780513688631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531196147942426185949 : Int) * (-780513688631 : Int) * (10997834963346939622136228085760000 : Int) = (-7439229062496121443414498693245819 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7439229062496121443414498693245819) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1706341248911 : Int) * (8592058565114796579793928192 : Int) = (480032875331967775529765625 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082P02AtanValue.hi) = N3.frac (480032875331967775529765625) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7439229062496121443414498693245819 : Int) * 8592058565114796579793928192 + (480032875331967775529765625 : Int) * 10997834963346939622136228085760000) * (10997834963346939622136228085760000 : Int) = (-6824786982071202690736398693245819 : Int) * 10997834963346939622136228085760000 * 8592058565114796579793928192 := rfl
  have hBridge77 : ((q11EdgeS000G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P02AtanValue.hi)) = N3.frac (-6824786982071202690736398693245819) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-682309988186 : Int) * 10997834963346939622136228085760000 ≤ (-6824786982090985269666483545617717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9514342612391449405451024736452608 rfl
  have hInt80 : (-6824786982090985269666483545617717 : Int) * 1099511627776 < ((-682309988186 : Int)+1) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1483492350955490216685203349307391 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P02AtanValue.lo))) = N3.frac (-682309988186) 1099511627776 := root129_rdn_cert (-682309988186 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-682309988183 : Int)-1) * 10997834963346939622136228085760000 < (-6824786982071202690736398693245819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9269848246722366690404793063571455 rfl
  have hInt84 : (-6824786982071202690736398693245819 : Int) * 1099511627776 ≤ (-682309988183 : Int) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1727986716624572931731435022188544 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P02AtanValue.hi))) = N3.frac (-682309988183) 1099511627776 := root129_rup_cert (-682309988183 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082P02.g.lo = N3.frac (-341154994093) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-682309988186 : Int) * 549755813888 = (-341154994093 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P02AtanValue.lo))) = q11EdgeS000G020082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082P02.g.hi = N3.frac (-682309988183) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-682309988183 : Int) * 1099511627776 = (-682309988183 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P02AtanValue.hi))) = q11EdgeS000G020082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082P02.l.lo = N3.frac (1418509566919) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418509566919 : Int) * 2199023255552 = (1418509566919 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.lo) = q11EdgeS000G020082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082P02.l.hi = N3.frac (1418509566921) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418509566921 : Int) * 2199023255552 = (1418509566921 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P02LogValue.hi) = q11EdgeS000G020082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082P02.a.lo = N3.frac (1706341248909) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1706341248909 : Int) * 1099511627776 = (1706341248909 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082P02AtanValue.lo = q11EdgeS000G020082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082P02.a.hi = N3.frac (1706341248911) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1706341248911 : Int) * 1099511627776 = (1706341248911 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082P02AtanValue.hi = q11EdgeS000G020082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082P02_exact : edge (q11EdgeS000G020082X - pinnedEdge 2) q11EdgeS000G020082Y = q11EdgeS000G020082P02 := by
  rw [q11EdgeS000G020082P02U_exact]
  exact q11EdgeS000G020082P02AtU_exact

end Li2Lean.P0.Q11Data
end
