/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G028.Coordinates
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
def q11EdgeS000G028082P00U : Rat := ((10781043565932317819319 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082P00LogArgument : Rat := ((116293564487151468404679591780689735529623761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082P00AtanArgument : Rat := ((10781043565932317819319 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082P00U_exact : q11EdgeS000G028082X - pinnedEdge 0 = q11EdgeS000G028082P00U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 32 - (8 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (10781043565932317819319 : Int) * 5002389890224093405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G028082X - pinnedEdge 0) = N3.frac (10781043565932317819319) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082P00U = N3.frac (10781043565932317819319) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781043565932317819319 : Int) * 5002389890224093405000 = (10781043565932317819319 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X - pinnedEdge 0) = q11EdgeS000G028082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082P00LogArgument_exact : q11EdgeS000G028082P00U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082P00LogArgument := by
  have hBridge1 : q11EdgeS000G028082P00U = N3.frac (10781043565932317819319) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781043565932317819319 : Int) * (10781043565932317819319 : Int) * (25023904613816217267225568754164494025000000 : Int) = (116230900370530627278877091780689735529623761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082P00U * q11EdgeS000G028082P00U) = N3.frac (116230900370530627278877091780689735529623761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00U ^ 2) = (q11EdgeS000G028082P00U * q11EdgeS000G028082P00U) := pow_two q11EdgeS000G028082P00U
  have hBridge8 : (q11EdgeS000G028082P00U ^ 2) = N3.frac (116230900370530627278877091780689735529623761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt10 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50065603610000000 : Int) * (50065603610000000 : Int) * (1000956184552648690689022750166579761 : Int) = (2506564664833645032100000000000000 : Int) * 1000477978044818681 * 1000477978044818681 := rfl
  have hBridge14 : (q11EdgeS000G028082Y * q11EdgeS000G028082Y) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G028082Y ^ 2) = (q11EdgeS000G028082Y * q11EdgeS000G028082Y) := pow_two q11EdgeS000G028082Y
  have hBridge16 : (q11EdgeS000G028082Y ^ 2) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := hBridge15.trans hBridge14
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116230900370530627278877091780689735529623761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (116293564487151468404679591780689735529623761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082P00U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (116293564487151468404679591780689735529623761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082P00LogArgument = N3.frac (116293564487151468404679591780689735529623761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116293564487151468404679591780689735529623761 : Int) * 25023904613816217267225568754164494025000000 = (116293564487151468404679591780689735529623761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082P00U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082P00AtanArgument_exact : q11EdgeS000G028082P00U / q11EdgeS000G028082Y = q11EdgeS000G028082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G028082P00U = N3.frac (10781043565932317819319) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781043565932317819319 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (10781043565932317819319 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082P00U / q11EdgeS000G028082Y) = N3.frac (10781043565932317819319) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082P00AtanArgument = N3.frac (10781043565932317819319) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10781043565932317819319 : Int) * 250328018050000000000 = (10781043565932317819319 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082P00U / q11EdgeS000G028082Y) = q11EdgeS000G028082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082P00LogK : Int := 2
def q11EdgeS000G028082P00LogDown : Rat := ((1277439795691 : Rat) / 1099511627776)
def q11EdgeS000G028082P00LogUp : Rat := ((319359948923 : Rat) / 274877906944)
def q11EdgeS000G028082P00LogY : Rat := ((177928167915 : Rat) / 2376951423467)
theorem q11EdgeS000G028082P00LogK_exact : logRed q11EdgeS000G028082P00LogArgument = q11EdgeS000G028082P00LogK := by
  have hBridge1 : q11EdgeS000G028082P00LogArgument = N3.frac (116293564487151468404679591780689735529623761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5720441796924853107208611412441898574302159 : Int) * 116293564487151468404679591780689735529623761 + (26584602893601919333096082184584126154365136 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082P00LogArgument.num = (116293564487151468404679591780689735529623761 : Int) ∧ q11EdgeS000G028082P00LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (-5720441796924853107208611412441898574302159) (26584602893601919333096082184584126154365136) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116293564487151468404679591780689735529623761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116293564487151468404679591780689735529623761 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116293564487151468404679591780689735529623761 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100095618455264869068902275016657976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116293564487151468404679591780689735529623761 : Int) * 1 * (100095618455264869068902275016657976100000000 : Int) = (116293564487151468404679591780689735529623761 : Int) * 25023904613816217267225568754164494025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082P00LogArgument / pow2z (2 : Int)) = N3.frac (116293564487151468404679591780689735529623761) (100095618455264869068902275016657976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100095618455264869068902275016657976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100095618455264869068902275016657976099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116293564487151468404679591780689735529623761 : Int) * 3 ≤ (4 : Int) * 100095618455264869068902275016657976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51501780359605071061570324724562697811128717 rfl
  have hBridge42 : (q11EdgeS000G028082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100095618455264869068902275016657976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100095618455264869068902275016657976099999999 rfl
  have hInt45 : (2 : Int) * 100095618455264869068902275016657976100000000 ≤ (116293564487151468404679591780689735529623761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148689456550924667076234225308753254388871283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G028082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G028082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116293564487151468404679591780689735529623761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G028082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G028082P00LogDown_exact : rdn (q11EdgeS000G028082P00LogArgument / pow2z q11EdgeS000G028082P00LogK) = q11EdgeS000G028082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P00LogArgument = N3.frac (116293564487151468404679591780689735529623761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100095618455264869068902275016657976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116293564487151468404679591780689735529623761 : Int) * 1 * (100095618455264869068902275016657976100000000 : Int) = (116293564487151468404679591780689735529623761 : Int) * 25023904613816217267225568754164494025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P00LogArgument / pow2z q11EdgeS000G028082P00LogK) = N3.frac (116293564487151468404679591780689735529623761) (100095618455264869068902275016657976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100095618455264869068902275016657976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277439795691 : Int) * 100095618455264869068902275016657976100000000 ≤ (116293564487151468404679591780689735529623761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83294296429504255588702905382001940857185536 rfl
  have hInt18 : (116293564487151468404679591780689735529623761 : Int) * 1099511627776 < ((1277439795691 : Int)+1) * 100095618455264869068902275016657976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16801322025760613480199369634656035242814463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082P00LogArgument / pow2z q11EdgeS000G028082P00LogK)) = N3.frac (1277439795691) 1099511627776 := root129_rdn_cert (1277439795691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P00LogDown = N3.frac (1277439795691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277439795691 : Int) * 1099511627776 = (1277439795691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082P00LogArgument / pow2z q11EdgeS000G028082P00LogK)) = q11EdgeS000G028082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P00LogUp_exact : rup (q11EdgeS000G028082P00LogArgument / pow2z q11EdgeS000G028082P00LogK) = q11EdgeS000G028082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P00LogArgument = N3.frac (116293564487151468404679591780689735529623761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100095618455264869068902275016657976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116293564487151468404679591780689735529623761 : Int) * 1 * (100095618455264869068902275016657976100000000 : Int) = (116293564487151468404679591780689735529623761 : Int) * 25023904613816217267225568754164494025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P00LogArgument / pow2z q11EdgeS000G028082P00LogK) = N3.frac (116293564487151468404679591780689735529623761) (100095618455264869068902275016657976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100095618455264869068902275016657976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277439795692 : Int)-1) * 100095618455264869068902275016657976100000000 < (116293564487151468404679591780689735529623761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83294296429504255588702905382001940857185535 rfl
  have hInt18 : (116293564487151468404679591780689735529623761 : Int) * 1099511627776 ≤ (1277439795692 : Int) * 100095618455264869068902275016657976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16801322025760613480199369634656035242814464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082P00LogArgument / pow2z q11EdgeS000G028082P00LogK)) = N3.frac (1277439795692) 1099511627776 := root129_rup_cert (1277439795692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P00LogUp = N3.frac (319359948923) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277439795692 : Int) * 274877906944 = (319359948923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082P00LogArgument / pow2z q11EdgeS000G028082P00LogK)) = q11EdgeS000G028082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P00LogY_exact : logCoordinate q11EdgeS000G028082P00LogDown = q11EdgeS000G028082P00LogY := by
  have hBridge1 : q11EdgeS000G028082P00LogDown = N3.frac (1277439795691) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277439795691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (177928167915 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082P00LogDown - (1 : Rat)) = N3.frac (177928167915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277439795691 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2376951423467 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082P00LogDown + (1 : Rat)) = N3.frac (2376951423467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177928167915 : Int) * 1099511627776 * (2376951423467 : Int) = (177928167915 : Int) * 1099511627776 * (2376951423467 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082P00LogDown - (1 : Rat)) / (q11EdgeS000G028082P00LogDown + (1 : Rat))) = N3.frac (177928167915) (2376951423467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082P00LogDown = ((q11EdgeS000G028082P00LogDown - (1 : Rat)) / (q11EdgeS000G028082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082P00LogDown = N3.frac (177928167915) (2376951423467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt23 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177928167915 : Int) * 2376951423467 = (177928167915 : Int) * 2376951423467 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082P00LogDown = q11EdgeS000G028082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082P00LogH0 : Rat := ((444126753522964289585496949867849825286662162877888513251901787417800872686276251121275776032136518921421241225659202519468348 : Rat) / 443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573)
def q11EdgeS000G028082P00LogH1 : Rat := ((78725727545884001709636213816075495367356256019782080344668344481059710173985116064537378134950745037 : Rat) / 235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671)
def q11EdgeS000G028082P00LogH2 : Rat := ((13942957231611535785581439295990005830160539586084865126220618315857574427488 : Rat) / 69435659966378543559815967578158413298476078655795316034846384418035187913065)
def q11EdgeS000G028082P00LogH3 : Rat := ((352672151814217573326142231308099549046262069261831 : Rat) / 2457943811090932379243447512871024691971864060409917)
def q11EdgeS000G028082P00LogH4 : Rat := ((62433804661178069060326004 : Rat) / 559339908882657958271708811)
def q11EdgeS000G028082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P00LogP1 : Rat := ((31658432937588435447225 : Rat) / 5649898069521797558300089)
def q11EdgeS000G028082P00LogP2 : Rat := ((1002256376063784334256798786775200885760200625 : Rat) / 31921348195986134795369448219104216778855377407921)
def q11EdgeS000G028082P00LogP3 : Rat := ((31729866267885731559383256847280008018635212498979505413877599515625 : Rat) / 180352363549035178077444071631580294281756048456611210480120479007883604969)
def q11EdgeS000G028082P00LogP4 : Rat := ((1004517843360509887399652052085602168106891376208934050483642328516282120133011240250390625 : Rat) / 1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241)
def q11EdgeS000G028082P00LogP5 : Rat := ((31801460778639666890770639940582515869852201187027584196056162905864113013930532709388926335258706153402822265625 : Rat) / 5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449)
def q11EdgeS000G028082P00LogP6 : Rat := ((1006784413377912803145168737921500890118790251534236708540104345615663716187238321473304390305152691127443020084271912066075234619140625 : Rat) / 32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961)
theorem q11EdgeS000G028082P00LogH6_exact : hsum (q11EdgeS000G028082P00LogY ^ 2) 6 0 = q11EdgeS000G028082P00LogH6 := by
  have hBridge1 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt2 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge6 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge8 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082P00LogH5_exact : hsum (q11EdgeS000G028082P00LogY ^ 2) 5 1 = q11EdgeS000G028082P00LogH5 := by
  have hBridge1 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt2 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge6 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge8 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31658432937588435447225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5649898069521797558300089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH6)) = q11EdgeS000G028082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 5 0 q11EdgeS000G028082P00LogH6 q11EdgeS000G028082P00LogH5 q11EdgeS000G028082P00LogH6_exact hBridge32
theorem q11EdgeS000G028082P00LogH4_exact : hsum (q11EdgeS000G028082P00LogY ^ 2) 4 2 = q11EdgeS000G028082P00LogH4 := by
  have hBridge1 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt2 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge6 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge8 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P00LogH4 = N3.frac (62433804661178069060326004) (559339908882657958271708811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62148878764739773141300979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31658432937588435447225 : Int) * (1 : Int) * (62148878764739773141300979 : Int) = (31658432937588435447225 : Int) * 5649898069521797558300089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH5) = N3.frac (31658432937588435447225) (62148878764739773141300979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62148878764739773141300979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559339908882657958271708811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62148878764739773141300979 + (31658432937588435447225 : Int) * 9) * (559339908882657958271708811 : Int) = (62433804661178069060326004 : Int) * 9 * 62148878764739773141300979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH5)) = N3.frac (62433804661178069060326004) (559339908882657958271708811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559339908882657958271708811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559339908882657958271708811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62433804661178069060326004 : Int) * 559339908882657958271708811 = (62433804661178069060326004 : Int) * 559339908882657958271708811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH5)) = q11EdgeS000G028082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 4 1 q11EdgeS000G028082P00LogH5 q11EdgeS000G028082P00LogH4 q11EdgeS000G028082P00LogH5_exact hBridge32
theorem q11EdgeS000G028082P00LogH3_exact : hsum (q11EdgeS000G028082P00LogY ^ 2) 3 3 = q11EdgeS000G028082P00LogH3 := by
  have hBridge1 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt2 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge6 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge8 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P00LogH3 = N3.frac (352672151814217573326142231308099549046262069261831) (2457943811090932379243447512871024691971864060409917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P00LogH4 = N3.frac (62433804661178069060326004) (559339908882657958271708811) := rfl
  have hInt19 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559339908882657958271708811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351134830155847482749063930410146384567409151487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31658432937588435447225 : Int) * (62433804661178069060326004 : Int) * (351134830155847482749063930410146384567409151487131 : Int) = (219617379767155796725471556850452068407559682100 : Int) * 5649898069521797558300089 * 559339908882657958271708811 := rfl
  have hBridge23 : ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH4) = N3.frac (219617379767155796725471556850452068407559682100) (351134830155847482749063930410146384567409151487131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351134830155847482749063930410146384567409151487131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2457943811090932379243447512871024691971864060409917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351134830155847482749063930410146384567409151487131 + (219617379767155796725471556850452068407559682100 : Int) * 7) * (2457943811090932379243447512871024691971864060409917 : Int) = (352672151814217573326142231308099549046262069261831 : Int) * 7 * 351134830155847482749063930410146384567409151487131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH4)) = N3.frac (352672151814217573326142231308099549046262069261831) (2457943811090932379243447512871024691971864060409917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2457943811090932379243447512871024691971864060409917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2457943811090932379243447512871024691971864060409917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352672151814217573326142231308099549046262069261831 : Int) * 2457943811090932379243447512871024691971864060409917 = (352672151814217573326142231308099549046262069261831 : Int) * 2457943811090932379243447512871024691971864060409917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH4)) = q11EdgeS000G028082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 3 2 q11EdgeS000G028082P00LogH4 q11EdgeS000G028082P00LogH3 q11EdgeS000G028082P00LogH4_exact hBridge32
theorem q11EdgeS000G028082P00LogH2_exact : hsum (q11EdgeS000G028082P00LogY ^ 2) 2 4 = q11EdgeS000G028082P00LogH2 := by
  have hBridge1 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt2 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge6 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge8 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P00LogH2 = N3.frac (13942957231611535785581439295990005830160539586084865126220618315857574427488) (69435659966378543559815967578158413298476078655795316034846384418035187913065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P00LogH3 = N3.frac (352672151814217573326142231308099549046262069261831) (2457943811090932379243447512871024691971864060409917) := rfl
  have hInt19 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2457943811090932379243447512871024691971864060409917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13887131993275708711963193515631682659695215731159063206969276883607037582613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31658432937588435447225 : Int) * (352672151814217573326142231308099549046262069261831 : Int) * (13887131993275708711963193515631682659695215731159063206969276883607037582613 : Int) = (11165047667165414723649156071664634093064770985160383850268286450107368975 : Int) * 5649898069521797558300089 * 2457943811090932379243447512871024691971864060409917 := rfl
  have hBridge23 : ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH3) = N3.frac (11165047667165414723649156071664634093064770985160383850268286450107368975) (13887131993275708711963193515631682659695215731159063206969276883607037582613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13887131993275708711963193515631682659695215731159063206969276883607037582613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69435659966378543559815967578158413298476078655795316034846384418035187913065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13887131993275708711963193515631682659695215731159063206969276883607037582613 + (11165047667165414723649156071664634093064770985160383850268286450107368975 : Int) * 5) * (69435659966378543559815967578158413298476078655795316034846384418035187913065 : Int) = (13942957231611535785581439295990005830160539586084865126220618315857574427488 : Int) * 5 * 13887131993275708711963193515631682659695215731159063206969276883607037582613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH3)) = N3.frac (13942957231611535785581439295990005830160539586084865126220618315857574427488) (69435659966378543559815967578158413298476078655795316034846384418035187913065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69435659966378543559815967578158413298476078655795316034846384418035187913065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69435659966378543559815967578158413298476078655795316034846384418035187913065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13942957231611535785581439295990005830160539586084865126220618315857574427488 : Int) * 69435659966378543559815967578158413298476078655795316034846384418035187913065 = (13942957231611535785581439295990005830160539586084865126220618315857574427488 : Int) * 69435659966378543559815967578158413298476078655795316034846384418035187913065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH3)) = q11EdgeS000G028082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 2 3 q11EdgeS000G028082P00LogH3 q11EdgeS000G028082P00LogH2 q11EdgeS000G028082P00LogH3_exact hBridge32
theorem q11EdgeS000G028082P00LogH1_exact : hsum (q11EdgeS000G028082P00LogY ^ 2) 1 5 = q11EdgeS000G028082P00LogH1 := by
  have hBridge1 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt2 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge6 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge8 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P00LogH1 = N3.frac (78725727545884001709636213816075495367356256019782080344668344481059710173985116064537378134950745037) (235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P00LogH2 = N3.frac (13942957231611535785581439295990005830160539586084865126220618315857574427488) (69435659966378543559815967578158413298476078655795316034846384418035187913065) := rfl
  have hInt19 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69435659966378543559815967578158413298476078655795316034846384418035187913065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78460880240002819202209637022392599088235153106186318955371926091529748770423822447243438960182752557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31658432937588435447225 : Int) * (13942957231611535785581439295990005830160539586084865126220618315857574427488 : Int) * (78460880240002819202209637022392599088235153106186318955371926091529748770423822447243438960182752557 : Int) = (88282435293727502475525597894298759707034304531920463098806129843320467853764539097979724922664160 : Int) * 5649898069521797558300089 * 69435659966378543559815967578158413298476078655795316034846384418035187913065 := rfl
  have hBridge23 : ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH2) = N3.frac (88282435293727502475525597894298759707034304531920463098806129843320467853764539097979724922664160) (78460880240002819202209637022392599088235153106186318955371926091529748770423822447243438960182752557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78460880240002819202209637022392599088235153106186318955371926091529748770423822447243438960182752557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78460880240002819202209637022392599088235153106186318955371926091529748770423822447243438960182752557 + (88282435293727502475525597894298759707034304531920463098806129843320467853764539097979724922664160 : Int) * 3) * (235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671 : Int) = (78725727545884001709636213816075495367356256019782080344668344481059710173985116064537378134950745037 : Int) * 3 * 78460880240002819202209637022392599088235153106186318955371926091529748770423822447243438960182752557 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH2)) = N3.frac (78725727545884001709636213816075495367356256019782080344668344481059710173985116064537378134950745037) (235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78725727545884001709636213816075495367356256019782080344668344481059710173985116064537378134950745037 : Int) * 235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671 = (78725727545884001709636213816075495367356256019782080344668344481059710173985116064537378134950745037 : Int) * 235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH2)) = q11EdgeS000G028082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 1 4 q11EdgeS000G028082P00LogH2 q11EdgeS000G028082P00LogH1 q11EdgeS000G028082P00LogH2_exact hBridge32
theorem q11EdgeS000G028082P00LogH0_exact : hsum (q11EdgeS000G028082P00LogY ^ 2) 0 6 = q11EdgeS000G028082P00LogH0 := by
  have hBridge1 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt2 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge6 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge8 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P00LogH0 = N3.frac (444126753522964289585496949867849825286662162877888513251901787417800872686276251121275776032136518921421241225659202519468348) (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P00LogH1 = N3.frac (78725727545884001709636213816075495367356256019782080344668344481059710173985116064537378134950745037) (235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671) := rfl
  have hInt19 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31658432937588435447225 : Int) * (78725727545884001709636213816075495367356256019782080344668344481059710173985116064537378134950745037 : Int) * (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 : Int) = (830777721991409089067429058672267124228473439400175743374310232051699566888259043354491921315692627205872920576064681390775 : Int) * 5649898069521797558300089 * 235382640720008457606628911067177797264705459318558956866115778274589246311271467341730316880548257671 := rfl
  have hBridge23 : ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH1) = N3.frac (830777721991409089067429058672267124228473439400175743374310232051699566888259043354491921315692627205872920576064681390775) (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 + (830777721991409089067429058672267124228473439400175743374310232051699566888259043354491921315692627205872920576064681390775 : Int) * 1) * (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 : Int) = (444126753522964289585496949867849825286662162877888513251901787417800872686276251121275776032136518921421241225659202519468348 : Int) * 1 * 443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH1)) = N3.frac (444126753522964289585496949867849825286662162877888513251901787417800872686276251121275776032136518921421241225659202519468348) (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (444126753522964289585496949867849825286662162877888513251901787417800872686276251121275776032136518921421241225659202519468348 : Int) * 443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 = (444126753522964289585496949867849825286662162877888513251901787417800872686276251121275776032136518921421241225659202519468348 : Int) * 443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P00LogY ^ 2) * q11EdgeS000G028082P00LogH1)) = q11EdgeS000G028082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 0 5 q11EdgeS000G028082P00LogH1 q11EdgeS000G028082P00LogH0 q11EdgeS000G028082P00LogH1_exact hBridge32
theorem q11EdgeS000G028082P00LogP0_exact : (q11EdgeS000G028082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P00LogP0 := by
  have hBridge1 : q11EdgeS000G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082P00LogP1_exact : (q11EdgeS000G028082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P00LogP1 := by
  have hBridge1 : q11EdgeS000G028082P00LogP1 = N3.frac (31658432937588435447225) (5649898069521797558300089) := rfl
  have hBridge2 : q11EdgeS000G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt4 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge8 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge10 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31658432937588435447225 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 1 * 5649898069521797558300089 := rfl
  have hBridge15 : (q11EdgeS000G028082P00LogP0 * (q11EdgeS000G028082P00LogY ^ 2)) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31658432937588435447225 : Int) * 5649898069521797558300089 = (31658432937588435447225 : Int) * 5649898069521797558300089 := rfl
  have hBridge19 : (q11EdgeS000G028082P00LogP0 * (q11EdgeS000G028082P00LogY ^ 2)) = q11EdgeS000G028082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 0 q11EdgeS000G028082P00LogP0 q11EdgeS000G028082P00LogP1 q11EdgeS000G028082P00LogP0_exact hBridge19
theorem q11EdgeS000G028082P00LogP2_exact : (q11EdgeS000G028082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P00LogP2 := by
  have hBridge1 : q11EdgeS000G028082P00LogP2 = N3.frac (1002256376063784334256798786775200885760200625) (31921348195986134795369448219104216778855377407921) := rfl
  have hBridge2 : q11EdgeS000G028082P00LogP1 = N3.frac (31658432937588435447225) (5649898069521797558300089) := rfl
  have hBridge3 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt4 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge8 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge10 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge9.trans hBridge8
  have hInt11 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31921348195986134795369448219104216778855377407921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31658432937588435447225 : Int) * (31658432937588435447225 : Int) * (31921348195986134795369448219104216778855377407921 : Int) = (1002256376063784334256798786775200885760200625 : Int) * 5649898069521797558300089 * 5649898069521797558300089 := rfl
  have hBridge15 : (q11EdgeS000G028082P00LogP1 * (q11EdgeS000G028082P00LogY ^ 2)) = N3.frac (1002256376063784334256798786775200885760200625) (31921348195986134795369448219104216778855377407921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31921348195986134795369448219104216778855377407921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31921348195986134795369448219104216778855377407921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002256376063784334256798786775200885760200625 : Int) * 31921348195986134795369448219104216778855377407921 = (1002256376063784334256798786775200885760200625 : Int) * 31921348195986134795369448219104216778855377407921 := rfl
  have hBridge19 : (q11EdgeS000G028082P00LogP1 * (q11EdgeS000G028082P00LogY ^ 2)) = q11EdgeS000G028082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 1 q11EdgeS000G028082P00LogP1 q11EdgeS000G028082P00LogP2 q11EdgeS000G028082P00LogP1_exact hBridge19
theorem q11EdgeS000G028082P00LogP3_exact : (q11EdgeS000G028082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P00LogP3 := by
  have hBridge1 : q11EdgeS000G028082P00LogP3 = N3.frac (31729866267885731559383256847280008018635212498979505413877599515625) (180352363549035178077444071631580294281756048456611210480120479007883604969) := rfl
  have hBridge2 : q11EdgeS000G028082P00LogP2 = N3.frac (1002256376063784334256798786775200885760200625) (31921348195986134795369448219104216778855377407921) := rfl
  have hBridge3 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt4 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge8 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge10 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge9.trans hBridge8
  have hInt11 : (31921348195986134795369448219104216778855377407921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180352363549035178077444071631580294281756048456611210480120479007883604969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1002256376063784334256798786775200885760200625 : Int) * (31658432937588435447225 : Int) * (180352363549035178077444071631580294281756048456611210480120479007883604969 : Int) = (31729866267885731559383256847280008018635212498979505413877599515625 : Int) * 31921348195986134795369448219104216778855377407921 * 5649898069521797558300089 := rfl
  have hBridge15 : (q11EdgeS000G028082P00LogP2 * (q11EdgeS000G028082P00LogY ^ 2)) = N3.frac (31729866267885731559383256847280008018635212498979505413877599515625) (180352363549035178077444071631580294281756048456611210480120479007883604969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180352363549035178077444071631580294281756048456611210480120479007883604969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180352363549035178077444071631580294281756048456611210480120479007883604969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31729866267885731559383256847280008018635212498979505413877599515625 : Int) * 180352363549035178077444071631580294281756048456611210480120479007883604969 = (31729866267885731559383256847280008018635212498979505413877599515625 : Int) * 180352363549035178077444071631580294281756048456611210480120479007883604969 := rfl
  have hBridge19 : (q11EdgeS000G028082P00LogP2 * (q11EdgeS000G028082P00LogY ^ 2)) = q11EdgeS000G028082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 2 q11EdgeS000G028082P00LogP2 q11EdgeS000G028082P00LogP3 q11EdgeS000G028082P00LogP2_exact hBridge19
theorem q11EdgeS000G028082P00LogP4_exact : (q11EdgeS000G028082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P00LogP4 := by
  have hBridge1 : q11EdgeS000G028082P00LogP4 = N3.frac (1004517843360509887399652052085602168106891376208934050483642328516282120133011240250390625) (1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241) := rfl
  have hBridge2 : q11EdgeS000G028082P00LogP3 = N3.frac (31729866267885731559383256847280008018635212498979505413877599515625) (180352363549035178077444071631580294281756048456611210480120479007883604969) := rfl
  have hBridge3 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt4 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge8 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge10 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge9.trans hBridge8
  have hInt11 : (180352363549035178077444071631580294281756048456611210480120479007883604969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31729866267885731559383256847280008018635212498979505413877599515625 : Int) * (31658432937588435447225 : Int) * (1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241 : Int) = (1004517843360509887399652052085602168106891376208934050483642328516282120133011240250390625 : Int) * 180352363549035178077444071631580294281756048456611210480120479007883604969 * 5649898069521797558300089 := rfl
  have hBridge15 : (q11EdgeS000G028082P00LogP3 * (q11EdgeS000G028082P00LogY ^ 2)) = N3.frac (1004517843360509887399652052085602168106891376208934050483642328516282120133011240250390625) (1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004517843360509887399652052085602168106891376208934050483642328516282120133011240250390625 : Int) * 1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241 = (1004517843360509887399652052085602168106891376208934050483642328516282120133011240250390625 : Int) * 1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241 := rfl
  have hBridge19 : (q11EdgeS000G028082P00LogP3 * (q11EdgeS000G028082P00LogY ^ 2)) = q11EdgeS000G028082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 3 q11EdgeS000G028082P00LogP3 q11EdgeS000G028082P00LogP4 q11EdgeS000G028082P00LogP3_exact hBridge19
theorem q11EdgeS000G028082P00LogP5_exact : (q11EdgeS000G028082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P00LogP5 := by
  have hBridge1 : q11EdgeS000G028082P00LogP5 = N3.frac (31801460778639666890770639940582515869852201187027584196056162905864113013930532709388926335258706153402822265625) (5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449) := rfl
  have hBridge2 : q11EdgeS000G028082P00LogP4 = N3.frac (1004517843360509887399652052085602168106891376208934050483642328516282120133011240250390625) (1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241) := rfl
  have hBridge3 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt4 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge8 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge10 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge9.trans hBridge8
  have hInt11 : (1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1004517843360509887399652052085602168106891376208934050483642328516282120133011240250390625 : Int) * (31658432937588435447225 : Int) * (5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449 : Int) = (31801460778639666890770639940582515869852201187027584196056162905864113013930532709388926335258706153402822265625 : Int) * 1018972470649387262366358922368735053093963027353069077342492546643243490524984707107057648833542241 * 5649898069521797558300089 := rfl
  have hBridge15 : (q11EdgeS000G028082P00LogP4 * (q11EdgeS000G028082P00LogY ^ 2)) = N3.frac (31801460778639666890770639940582515869852201187027584196056162905864113013930532709388926335258706153402822265625) (5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31801460778639666890770639940582515869852201187027584196056162905864113013930532709388926335258706153402822265625 : Int) * 5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449 = (31801460778639666890770639940582515869852201187027584196056162905864113013930532709388926335258706153402822265625 : Int) * 5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449 := rfl
  have hBridge19 : (q11EdgeS000G028082P00LogP4 * (q11EdgeS000G028082P00LogY ^ 2)) = q11EdgeS000G028082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 4 q11EdgeS000G028082P00LogP4 q11EdgeS000G028082P00LogP5 q11EdgeS000G028082P00LogP4_exact hBridge19
theorem q11EdgeS000G028082P00LogP6_exact : (q11EdgeS000G028082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P00LogP6 := by
  have hBridge1 : q11EdgeS000G028082P00LogP6 = N3.frac (1006784413377912803145168737921500890118790251534236708540104345615663716187238321473304390305152691127443020084271912066075234619140625) (32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961) := rfl
  have hBridge2 : q11EdgeS000G028082P00LogP5 = N3.frac (31801460778639666890770639940582515869852201187027584196056162905864113013930532709388926335258706153402822265625) (5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449) := rfl
  have hBridge3 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hInt4 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge8 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge10 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge9.trans hBridge8
  have hInt11 : (5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31801460778639666890770639940582515869852201187027584196056162905864113013930532709388926335258706153402822265625 : Int) * (31658432937588435447225 : Int) * (32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961 : Int) = (1006784413377912803145168737921500890118790251534236708540104345615663716187238321473304390305152691127443020084271912066075234619140625 : Int) * 5757090594817829616836747023495812443667969992707640746863993210204534715836207689323653040400270471353446341624456335559449 * 5649898069521797558300089 := rfl
  have hBridge15 : (q11EdgeS000G028082P00LogP5 * (q11EdgeS000G028082P00LogY ^ 2)) = N3.frac (1006784413377912803145168737921500890118790251534236708540104345615663716187238321473304390305152691127443020084271912066075234619140625) (32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006784413377912803145168737921500890118790251534236708540104345615663716187238321473304390305152691127443020084271912066075234619140625 : Int) * 32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961 = (1006784413377912803145168737921500890118790251534236708540104345615663716187238321473304390305152691127443020084271912066075234619140625 : Int) * 32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961 := rfl
  have hBridge19 : (q11EdgeS000G028082P00LogP5 * (q11EdgeS000G028082P00LogY ^ 2)) = q11EdgeS000G028082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00LogY ^ 2) 5 q11EdgeS000G028082P00LogP5 q11EdgeS000G028082P00LogP6 q11EdgeS000G028082P00LogP5_exact hBridge19
def q11EdgeS000G028082P00LogPositive : QI := ⟨((1689164507479 : Rat) / 1099511627776), ((1689164507481 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P00LogPositive_exact : logPos q11EdgeS000G028082P00LogArgument q11EdgeS000G028082P00LogK = q11EdgeS000G028082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082P00LogArgument q11EdgeS000G028082P00LogK q11EdgeS000G028082P00LogDown q11EdgeS000G028082P00LogUp q11EdgeS000G028082P00LogY q11EdgeS000G028082P00LogH0 q11EdgeS000G028082P00LogP6 q11EdgeS000G028082P00LogPositive
    q11EdgeS000G028082P00LogDown_exact q11EdgeS000G028082P00LogUp_exact q11EdgeS000G028082P00LogY_exact q11EdgeS000G028082P00LogH0_exact q11EdgeS000G028082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P00LogDown = N3.frac (1277439795691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082P00LogUp = N3.frac (319359948923) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G028082P00LogY = N3.frac (177928167915) (2376951423467) := rfl
  have hBridge7 : q11EdgeS000G028082P00LogH0 = N3.frac (444126753522964289585496949867849825286662162877888513251901787417800872686276251121275776032136518921421241225659202519468348) (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573) := rfl
  have hBridge8 : q11EdgeS000G028082P00LogP6 = N3.frac (1006784413377912803145168737921500890118790251534236708540104345615663716187238321473304390305152691127443020084271912066075234619140625) (32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277439795691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277439795690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2376951423467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376951423466 rfl
  have hInt15 : (0 : Int) * 2376951423467 ≤ (177928167915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177928167915 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G028082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177928167915 : Int) * (444126753522964289585496949867849825286662162877888513251901787417800872686276251121275776032136518921421241225659202519468348 : Int) * (1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 : Int) = (79022659576377807925916987044807120773608638326414027026534083924763107935357297925583063306867918974854213299246810992448955279471654420 : Int) * 2376951423467 * 443295975800972880496429520809177558162433689438488337508527477185749173119387992077921284110820826294215368305083137838077573 := rfl
  have hBridge21 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0) = N3.frac (79022659576377807925916987044807120773608638326414027026534083924763107935357297925583063306867918974854213299246810992448955279471654420) (1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (79022659576377807925916987044807120773608638326414027026534083924763107935357297925583063306867918974854213299246810992448955279471654420 : Int) * (1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 : Int) = (158045319152755615851833974089614241547217276652828054053068167849526215870714595851166126613735837949708426598493621984897910558943308840 : Int) * 1 * 1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) = N3.frac (158045319152755615851833974089614241547217276652828054053068167849526215870714595851166126613735837949708426598493621984897910558943308840) (1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77315039616992099399642624134320765612570741326345591083601511967776283793483302246283911748984870928260812405714806287503994490822251232747756670330872363781787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177928167915 : Int) * (1006784413377912803145168737921500890118790251534236708540104345615663716187238321473304390305152691127443020084271912066075234619140625 : Int) * (77315039616992099399642624134320765612570741326345591083601511967776283793483302246283911748984870928260812405714806287503994490822251232747756670330872363781787 : Int) = (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875 : Int) * 2376951423467 * 32526975037723352774225297404724266308476641072814637702672595240760282805345429297899284947593943680579138493771544194873806367988271529307241490961 := rfl
  have hBridge31 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) = N3.frac (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875) (77315039616992099399642624134320765612570741326345591083601511967776283793483302246283911748984870928260812405714806287503994490822251232747756670330872363781787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2376951423467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (177928167915 : Int) * (177928167915 : Int) * (5649898069521797558300089 : Int) = (31658432937588435447225 : Int) * 2376951423467 * 2376951423467 := rfl
  have hBridge36 : (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) = N3.frac (31658432937588435447225) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G028082P00LogY ^ 2) = (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogY) := pow_two q11EdgeS000G028082P00LogY
  have hBridge38 : (q11EdgeS000G028082P00LogY ^ 2) = N3.frac (31658432937588435447225) (5649898069521797558300089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5649898069521797558300089 - (31658432937588435447225 : Int) * 1) * (5649898069521797558300089 : Int) = (5618239636584209122852864 : Int) * 1 * 5649898069521797558300089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2)) = N3.frac (5618239636584209122852864) (5649898069521797558300089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77315039616992099399642624134320765612570741326345591083601511967776283793483302246283911748984870928260812405714806287503994490822251232747756670330872363781787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5649898069521797558300089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76881815341675446410772549658865426759734180599023951353995244017765541758815556261001837666111850088950031915142891817671832644344099593924632033441498227802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5618239636584209122852864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875 : Int) * 5649898069521797558300089 * (76881815341675446410772549658865426759734180599023951353995244017765541758815556261001837666111850088950031915142891817671832644344099593924632033441498227802112 : Int) = (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875 : Int) * 77315039616992099399642624134320765612570741326345591083601511967776283793483302246283911748984870928260812405714806287503994490822251232747756670330872363781787 * (5618239636584209122852864 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))) = N3.frac (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875) (76881815341675446410772549658865426759734180599023951353995244017765541758815556261001837666111850088950031915142891817671832644344099593924632033441498227802112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76881815341675446410772549658865426759734180599023951353995244017765541758815556261001837666111850088950031915142891817671832644344099593924632033441498227802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38440907670837723205386274829432713379867090299511975676997622008882770879407778130500918833055925044475015957571445908835916322172049796962316016720749113901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875 : Int) * (38440907670837723205386274829432713379867090299511975676997622008882770879407778130500918833055925044475015957571445908835916322172049796962316016720749113901056 : Int) = (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875 : Int) * 1 * 76881815341675446410772549658865426759734180599023951353995244017765541758815556261001837666111850088950031915142891817671832644344099593924632033441498227802112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2)))) = N3.frac (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875) (38440907670837723205386274829432713379867090299511975676997622008882770879407778130500918833055925044475015957571445908835916322172049796962316016720749113901056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G028082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G028082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G028082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G028082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((319359948923 : Int) * 1099511627776 - (1277439795691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G028082P00LogUp - q11EdgeS000G028082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277439795691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277439795691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277439795691 : Int) = (1 : Int) * 1099511627776 * (1277439795691 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G028082P00LogUp - q11EdgeS000G028082P00LogDown) / q11EdgeS000G028082P00LogDown) = N3.frac (1) (1277439795691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38440907670837723205386274829432713379867090299511975676997622008882770879407778130500918833055925044475015957571445908835916322172049796962316016720749113901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((158045319152755615851833974089614241547217276652828054053068167849526215870714595851166126613735837949708426598493621984897910558943308840 : Int) * 38440907670837723205386274829432713379867090299511975676997622008882770879407778130500918833055925044475015957571445908835916322172049796962316016720749113901056 - (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875 : Int) * 1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591) * (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 : Int) = (443968238220292735018223777233263912102492655804166363394736642912159522525448720299090236684559914378204020311071102230950638263499503977173110782553686465649505 : Int) * 1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 * 38440907670837723205386274829432713379867090299511975676997622008882770879407778130500918833055925044475015957571445908835916322172049796962316016720749113901056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))))) = N3.frac (443968238220292735018223777233263912102492655804166363394736642912159522525448720299090236684559914378204020311071102230950638263499503977173110782553686465649505) (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G028082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((443968238220292735018223777233263912102492655804166363394736642912159522525448720299090236684559914378204020311071102230950638263499503977173110782553686465649505 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312) * (1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 : Int) = (2168335953155550673344503628913795947516545450703452187314681153710599490421815660877268029974908748005640182096735969770769556614378213183172780947240913292138907121740841001429 : Int) * 2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))))) + ((q11EdgeS000G028082P00LogK : Rat) * L2.lo)) = N3.frac (2168335953155550673344503628913795947516545450703452187314681153710599490421815660877268029974908748005640182096735969770769556614378213183172780947240913292138907121740841001429) (1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38440907670837723205386274829432713379867090299511975676997622008882770879407778130500918833055925044475015957571445908835916322172049796962316016720749113901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((158045319152755615851833974089614241547217276652828054053068167849526215870714595851166126613735837949708426598493621984897910558943308840 : Int) * 38440907670837723205386274829432713379867090299511975676997622008882770879407778130500918833055925044475015957571445908835916322172049796962316016720749113901056 + (179135306157710041590241923321905438465878076171648755448480600518325007747935843643224853748121906116637812342149050220610748920337474197998046875 : Int) * 1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591) * (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 : Int) = (443968238220320321855372064579668809358684229241690108618467076820498588537928542350283418804480971005681231084613064454051329217233478032506842753580178164868255 : Int) * 1053693000697315273779451431098415294551747942915811457777572715147748864212947500505481915449592092437824362240635039615997456097118605591 * 38440907670837723205386274829432713379867090299511975676997622008882770879407778130500918833055925044475015957571445908835916322172049796962316016720749113901056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))))) = N3.frac (443968238220320321855372064579668809358684229241690108618467076820498588537928542350283418804480971005681231084613064454051329217233478032506842753580178164868255) (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277439795691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((443968238220320321855372064579668809358684229241690108618467076820498588537928542350283418804480971005681231084613064454051329217233478032506842753580178164868255 : Int) * 1277439795691 + (1 : Int) * 2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312) * (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 : Int) = (443968238222637417268117830619161432827938931858023402388429923587836449480685153002349085003232197013015853893476124703249708623273733250353278701533569653859487 : Int) * 2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 * 1277439795691 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))))) + ((q11EdgeS000G028082P00LogUp - q11EdgeS000G028082P00LogDown) / q11EdgeS000G028082P00LogDown)) = N3.frac (443968238222637417268117830619161432827938931858023402388429923587836449480685153002349085003232197013015853893476124703249708623273733250353278701533569653859487) (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G028082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((443968238222637417268117830619161432827938931858023402388429923587836449480685153002349085003232197013015853893476124703249708623273733250353278701533569653859487 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312) * (1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 : Int) = (2168335953156668704968255246902004017365119022088640135948920737957140404580395518938403701129932838041512152789702256873062677388285031545952826948958661389054237372755071426091 : Int) * 2959949890654504686814743161866318930249765953062422127128816894683973357714398916048570750145306228424576228733001334980365556807247834366098333287497681770381312 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))))) + ((q11EdgeS000G028082P00LogUp - q11EdgeS000G028082P00LogDown) / q11EdgeS000G028082P00LogDown)) + ((q11EdgeS000G028082P00LogK : Rat) * L2.hi)) = N3.frac (2168335953156668704968255246902004017365119022088640135948920737957140404580395518938403701129932838041512152789702256873062677388285031545952826948958661389054237372755071426091) (1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689164507479 : Int) * 1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 ≤ (2168335953155550673344503628913795947516545450703452187314681153710599490421815660877268029974908748005640182096735969770769556614378213183172780947240913292138907121740841001429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239360100765255498624275646404124318120592555722420216145828917523880931983828312930684695201130938945540533760447716937832121870495062654369677009326098702951088300401732091904 rfl
  have hInt114 : (2168335953155550673344503628913795947516545450703452187314681153710599490421815660877268029974908748005640182096735969770769556614378213183172780947240913292138907121740841001429 : Int) * 1099511627776 < ((1689164507479 : Int)+1) * 1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1172053993518089097673342819909389881255402104208010256766395325012651163789105130161933651082450903679398540151696626905802272206447302212887600139634816753048911699598267908095 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))))) + ((q11EdgeS000G028082P00LogK : Rat) * L2.lo))) = N3.frac (1689164507479) 1099511627776 := root129_rdn_cert (1689164507479 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689164507481 : Int)-1) * 1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 < (2168335953156668704968255246902004017365119022088640135948920737957140404580395518938403701129932838041512152789702256873062677388285031545952826948958661389054237372755071426091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57234777018096780455034432674843424166334394323031066121291698870573969497211984676853624752321824476930505581566817499444452799008369787954102008866151988222257460461086703615 rfl
  have hInt118 : (2168335953156668704968255246902004017365119022088640135948920737957140404580395518938403701129932838041512152789702256873062677388285031545952826948958661389054237372755071426091 : Int) * 1099511627776 ≤ (1689164507481 : Int) * 1411414094283344596297618466313514199375994659930430472912224242536532095772933443092618346283581842624939073912144343843634394076942364867257277148960915456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1354179317265247815842584033638670775209660265607399406790932543665958126275721458415764721531260018148008568330577526344189941277933995079303175140094763467777742539538913296384 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))))) + ((q11EdgeS000G028082P00LogUp - q11EdgeS000G028082P00LogDown) / q11EdgeS000G028082P00LogDown)) + ((q11EdgeS000G028082P00LogK : Rat) * L2.hi))) = N3.frac (1689164507481) 1099511627776 := root129_rup_cert (1689164507481 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G028082P00LogPositive.lo = N3.frac (1689164507479) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G028082P00LogPositive.hi = N3.frac (1689164507481) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689164507479 : Int) * 1099511627776 = (1689164507479 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))))) + ((q11EdgeS000G028082P00LogK : Rat) * L2.lo))) = q11EdgeS000G028082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689164507481 : Int) * 1099511627776 = (1689164507481 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P00LogY * q11EdgeS000G028082P00LogP6) / ((1 : Rat) - (q11EdgeS000G028082P00LogY ^ 2))))) + ((q11EdgeS000G028082P00LogUp - q11EdgeS000G028082P00LogDown) / q11EdgeS000G028082P00LogDown)) + ((q11EdgeS000G028082P00LogK : Rat) * L2.hi))) = q11EdgeS000G028082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G028082P00LogValue : QI := ⟨((1689164507479 : Rat) / 1099511627776), ((1689164507481 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P00LogValue_exact : logI q11EdgeS000G028082P00LogArgument = q11EdgeS000G028082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082P00LogArgument q11EdgeS000G028082P00LogK q11EdgeS000G028082P00LogPositive q11EdgeS000G028082P00LogValue q11EdgeS000G028082P00LogK_exact q11EdgeS000G028082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P00LogArgument = N3.frac (116293564487151468404679591780689735529623761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (116293564487151468404679591780689735529623761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116293564487151468404679591780689735529623760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P00LogPositive.lo = N3.frac (1689164507479) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082P00LogPositive.hi = N3.frac (1689164507481) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082P00LogValue.lo = N3.frac (1689164507479) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082P00LogValue.hi = N3.frac (1689164507481) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689164507479 : Int) * 1099511627776 = (1689164507479 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082P00LogPositive.lo = q11EdgeS000G028082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689164507481 : Int) * 1099511627776 = (1689164507481 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082P00LogPositive.hi = q11EdgeS000G028082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082P00AtanMagnitude : Rat := ((10781043565932317819319 : Rat) / 250328018050000000000)
def q11EdgeS000G028082P00AtanReduced : Rat := ((250328018050000000000 : Rat) / 10781043565932317819319)
def q11EdgeS000G028082P00AtanRatio : Rat := ((250328018050000000000 : Rat) / 10781043565932317819319)
def q11EdgeS000G028082P00AtanDown : Rat := ((12764931563 : Rat) / 549755813888)
def q11EdgeS000G028082P00AtanUp : Rat := ((25529863127 : Rat) / 1099511627776)
def q11EdgeS000G028082P00AtanIndex : Nat := 0
theorem q11EdgeS000G028082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082P00AtanArgument = q11EdgeS000G028082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082P00AtanArgument = N3.frac (10781043565932317819319) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (10781043565932317819319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781043565932317819319 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082P00AtanMagnitude = N3.frac (10781043565932317819319) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781043565932317819319 : Int) * 250328018050000000000 = (10781043565932317819319 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082P00AtanArgument = q11EdgeS000G028082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082P00AtanMagnitude = q11EdgeS000G028082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G028082P00AtanMagnitude = N3.frac (10781043565932317819319) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (10781043565932317819319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10530715547882317819318 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (10781043565932317819319 : Int) = (250328018050000000000 : Int) * 1 * (10781043565932317819319 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082P00AtanMagnitude) = N3.frac (250328018050000000000) (10781043565932317819319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082P00AtanReduced = N3.frac (250328018050000000000) (10781043565932317819319) := rfl
  have hInt14 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 10781043565932317819319 = (250328018050000000000 : Int) * 10781043565932317819319 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082P00AtanMagnitude) = q11EdgeS000G028082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082P00AtanIndex_exact : atIdx q11EdgeS000G028082P00AtanReduced = q11EdgeS000G028082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G028082P00AtanReduced = N3.frac (250328018050000000000) (10781043565932317819319) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10781043565932317819319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781043565932317819318 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 10781043565932317819319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8778419421532317819318 rfl
  have hBridge13 : q11EdgeS000G028082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082P00AtanIndex]
theorem q11EdgeS000G028082P00AtanRatio_exact : (q11EdgeS000G028082P00AtanReduced - (q11EdgeS000G028082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082P00AtanReduced * ((q11EdgeS000G028082P00AtanIndex : Rat) / 4)) = q11EdgeS000G028082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G028082P00AtanReduced = N3.frac (250328018050000000000) (10781043565932317819319) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 10781043565932317819319) * (10781043565932317819319 : Int) = (250328018050000000000 : Int) * 10781043565932317819319 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082P00AtanReduced - ((q11EdgeS000G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (10781043565932317819319) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10781043565932317819319 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082P00AtanReduced * ((q11EdgeS000G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082P00AtanReduced * ((q11EdgeS000G028082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (10781043565932317819319 : Int) = (250328018050000000000 : Int) * 10781043565932317819319 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P00AtanReduced - ((q11EdgeS000G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P00AtanReduced * ((q11EdgeS000G028082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (10781043565932317819319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082P00AtanRatio = N3.frac (250328018050000000000) (10781043565932317819319) := rfl
  have hInt35 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10781043565932317819319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 10781043565932317819319 = (250328018050000000000 : Int) * 10781043565932317819319 := rfl
  have hBridge38 : ((q11EdgeS000G028082P00AtanReduced - ((q11EdgeS000G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P00AtanReduced * ((q11EdgeS000G028082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082P00AtanDown_exact : rdn q11EdgeS000G028082P00AtanRatio = q11EdgeS000G028082P00AtanDown := by
  have hBridge1 : q11EdgeS000G028082P00AtanRatio = N3.frac (250328018050000000000) (10781043565932317819319) := rfl
  have hInt2 : 0 < (10781043565932317819319 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25529863126 : Int) * 10781043565932317819319 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10400378849655131468806 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((25529863126 : Int)+1) * 10781043565932317819319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380664716277186350512 rfl
  have hBridge5 : (rdn q11EdgeS000G028082P00AtanRatio) = N3.frac (25529863126) 1099511627776 := root129_rdn_cert (25529863126 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25529863126 : Int) * 549755813888 = (12764931563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082P00AtanRatio) = q11EdgeS000G028082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082P00AtanUp_exact : rup q11EdgeS000G028082P00AtanRatio = q11EdgeS000G028082P00AtanUp := by
  have hBridge1 : q11EdgeS000G028082P00AtanRatio = N3.frac (250328018050000000000) (10781043565932317819319) := rfl
  have hInt2 : 0 < (10781043565932317819319 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25529863127 : Int)-1) * 10781043565932317819319 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10400378849655131468805 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (25529863127 : Int) * 10781043565932317819319 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380664716277186350513 rfl
  have hBridge5 : (rup q11EdgeS000G028082P00AtanRatio) = N3.frac (25529863127) 1099511627776 := root129_rup_cert (25529863127 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P00AtanUp = N3.frac (25529863127) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25529863127 : Int) * 1099511627776 = (25529863127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082P00AtanRatio) = q11EdgeS000G028082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082P00AtanH0 : Rat := ((8736219120016002435988857162920343831943263860103124904364607659626292007946850772969386194381943608261470969804804878397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G028082P00AtanH1 : Rat := ((9633856583607877309890713897389870689364567779876827209609949856421322999888190506807907484270427 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G028082P00AtanH2 : Rat := ((19124276438279284827151540320633081024287683897086629557497652574064527437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G028082P00AtanH3 : Rat := ((9039251062055205615130299909226389533236327918735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G028082P00AtanH4 : Rat := ((3323079512639957567835263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G028082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P00AtanP1 : Rat := ((162943477808073622969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G028082P00AtanP2 : Rat := ((26550576960190181250094826564245564374961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G028082P00AtanP3 : Rat := ((4326243347704299630288796266115036117657092922059853258079209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G028082P00AtanP4 : Rat := ((704933136918981685434019568891596113521124500553977721510397020390257986603751521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G028082P00AtanP5 : Rat := ((114864256951733817024963063416063795055494298140248438801005207117846776332573031583259476381514285849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G028082P00AtanP6 : Rat := ((18716381503555705589158967039062168188181221196371500169369894362561454643623429211886806552071463511020092397432118065681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G028082P00AtanH6_exact : hsum (-q11EdgeS000G028082P00AtanDown ^ 2) 6 0 = q11EdgeS000G028082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge8 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (-162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082P00AtanH5_exact : hsum (-q11EdgeS000G028082P00AtanDown ^ 2) 5 1 = q11EdgeS000G028082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge8 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (-162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-162943477808073622969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH6)) = q11EdgeS000G028082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P00AtanDown ^ 2) 5 0 q11EdgeS000G028082P00AtanH6 q11EdgeS000G028082P00AtanH5 q11EdgeS000G028082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2ff6e9c5dc651ed5 : q11EdgeS000G028082P00AtanH4 = N3.frac (3323079512639957567835263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanH4_exact : hsum (-q11EdgeS000G028082P00AtanDown ^ 2) 4 2 = q11EdgeS000G028082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge8 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (-162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P00AtanH4 = N3.frac (3323079512639957567835263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ff6e9c5dc651ed5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-162943477808073622969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-162943477808073622969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH5) = N3.frac (-162943477808073622969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-162943477808073622969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323079512639957567835263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH5)) = N3.frac (3323079512639957567835263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323079512639957567835263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323079512639957567835263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH5)) = q11EdgeS000G028082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P00AtanDown ^ 2) 4 1 q11EdgeS000G028082P00AtanH5 q11EdgeS000G028082P00AtanH4 q11EdgeS000G028082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a84930b1980c576 : q11EdgeS000G028082P00AtanH3 = N3.frac (9039251062055205615130299909226389533236327918735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanH3_exact : hsum (-q11EdgeS000G028082P00AtanDown ^ 2) 3 3 = q11EdgeS000G028082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge8 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (-162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P00AtanH3 = N3.frac (9039251062055205615130299909226389533236327918735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a84930b1980c576
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P00AtanH4 = N3.frac (3323079512639957567835263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ff6e9c5dc651ed5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-162943477808073622969 : Int) * (3323079512639957567835263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-541474132822313036428570457944521554964955847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH4) = N3.frac (-541474132822313036428570457944521554964955847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-541474132822313036428570457944521554964955847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039251062055205615130299909226389533236327918735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH4)) = N3.frac (9039251062055205615130299909226389533236327918735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039251062055205615130299909226389533236327918735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039251062055205615130299909226389533236327918735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH4)) = q11EdgeS000G028082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P00AtanDown ^ 2) 3 2 q11EdgeS000G028082P00AtanH4 q11EdgeS000G028082P00AtanH3 q11EdgeS000G028082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_31d06d36089884f7 : q11EdgeS000G028082P00AtanH2 = N3.frac (19124276438279284827151540320633081024287683897086629557497652574064527437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanH2_exact : hsum (-q11EdgeS000G028082P00AtanDown ^ 2) 2 4 = q11EdgeS000G028082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge8 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (-162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P00AtanH2 = N3.frac (19124276438279284827151540320633081024287683897086629557497652574064527437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_31d06d36089884f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P00AtanH3 = N3.frac (9039251062055205615130299909226389533236327918735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a84930b1980c576
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-162943477808073622969 : Int) * (9039251062055205615130299909226389533236327918735 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1472887004831598323520585919766705981358034753936394682572914861424215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH3) = N3.frac (-1472887004831598323520585919766705981358034753936394682572914861424215) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1472887004831598323520585919766705981358034753936394682572914861424215 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19124276438279284827151540320633081024287683897086629557497652574064527437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH3)) = N3.frac (19124276438279284827151540320633081024287683897086629557497652574064527437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19124276438279284827151540320633081024287683897086629557497652574064527437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19124276438279284827151540320633081024287683897086629557497652574064527437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH3)) = q11EdgeS000G028082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P00AtanDown ^ 2) 2 3 q11EdgeS000G028082P00AtanH3 q11EdgeS000G028082P00AtanH2 q11EdgeS000G028082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24e7e7f77a59eb13 : q11EdgeS000G028082P00AtanH1 = N3.frac (9633856583607877309890713897389870689364567779876827209609949856421322999888190506807907484270427) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanH1_exact : hsum (-q11EdgeS000G028082P00AtanDown ^ 2) 1 5 = q11EdgeS000G028082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge8 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (-162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P00AtanH1 = N3.frac (9633856583607877309890713897389870689364567779876827209609949856421322999888190506807907484270427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24e7e7f77a59eb13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P00AtanH2 = N3.frac (19124276438279284827151540320633081024287683897086629557497652574064527437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_31d06d36089884f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-162943477808073622969 : Int) * (19124276438279284827151540320633081024287683897086629557497652574064527437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3116176113416225914950440992288265190603014349477279799554272620332403536183849741003493900453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH2) = N3.frac (-3116176113416225914950440992288265190603014349477279799554272620332403536183849741003493900453) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3116176113416225914950440992288265190603014349477279799554272620332403536183849741003493900453 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633856583607877309890713897389870689364567779876827209609949856421322999888190506807907484270427 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH2)) = N3.frac (9633856583607877309890713897389870689364567779876827209609949856421322999888190506807907484270427) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633856583607877309890713897389870689364567779876827209609949856421322999888190506807907484270427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633856583607877309890713897389870689364567779876827209609949856421322999888190506807907484270427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH2)) = q11EdgeS000G028082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P00AtanDown ^ 2) 1 4 q11EdgeS000G028082P00AtanH2 q11EdgeS000G028082P00AtanH1 q11EdgeS000G028082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0876d54bffda7f2e : q11EdgeS000G028082P00AtanH0 = N3.frac (8736219120016002435988857162920343831943263860103124904364607659626292007946850772969386194381943608261470969804804878397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanH0_exact : hsum (-q11EdgeS000G028082P00AtanDown ^ 2) 0 6 = q11EdgeS000G028082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge8 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (-162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P00AtanH0 = N3.frac (8736219120016002435988857162920343831943263860103124904364607659626292007946850772969386194381943608261470969804804878397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0876d54bffda7f2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P00AtanH1 = N3.frac (9633856583607877309890713897389870689364567779876827209609949856421322999888190506807907484270427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24e7e7f77a59eb13
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-162943477808073622969 : Int) * (9633856583607877309890713897389870689364567779876827209609949856421322999888190506807907484270427 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1569774096437274126142769687503965471219120515292548719605885699239252100370652217841490301335284243806853325634637763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH1) = N3.frac (-1569774096437274126142769687503965471219120515292548719605885699239252100370652217841490301335284243806853325634637763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1569774096437274126142769687503965471219120515292548719605885699239252100370652217841490301335284243806853325634637763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736219120016002435988857162920343831943263860103124904364607659626292007946850772969386194381943608261470969804804878397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH1)) = N3.frac (8736219120016002435988857162920343831943263860103124904364607659626292007946850772969386194381943608261470969804804878397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736219120016002435988857162920343831943263860103124904364607659626292007946850772969386194381943608261470969804804878397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736219120016002435988857162920343831943263860103124904364607659626292007946850772969386194381943608261470969804804878397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P00AtanDown ^ 2)) * q11EdgeS000G028082P00AtanH1)) = q11EdgeS000G028082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P00AtanDown ^ 2) 0 5 q11EdgeS000G028082P00AtanH1 q11EdgeS000G028082P00AtanH0 q11EdgeS000G028082P00AtanH1_exact hBridge33
theorem q11EdgeS000G028082P00AtanP0_exact : (q11EdgeS000G028082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_53c84fccab69a610 : q11EdgeS000G028082P00AtanP1 = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanP1_exact : (q11EdgeS000G028082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G028082P00AtanP1 = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53c84fccab69a610
  have hBridge2 : q11EdgeS000G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge10 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (162943477808073622969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P00AtanP0 * (q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162943477808073622969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (162943477808073622969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P00AtanP0 * (q11EdgeS000G028082P00AtanDown ^ 2)) = q11EdgeS000G028082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00AtanDown ^ 2) 0 q11EdgeS000G028082P00AtanP0 q11EdgeS000G028082P00AtanP1 q11EdgeS000G028082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9841a524d2db9311 : q11EdgeS000G028082P00AtanP2 = N3.frac (26550576960190181250094826564245564374961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanP2_exact : (q11EdgeS000G028082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G028082P00AtanP2 = N3.frac (26550576960190181250094826564245564374961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9841a524d2db9311
  have hBridge2 : q11EdgeS000G028082P00AtanP1 = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53c84fccab69a610
  have hBridge3 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge10 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162943477808073622969 : Int) * (162943477808073622969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (26550576960190181250094826564245564374961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P00AtanP1 * (q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (26550576960190181250094826564245564374961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26550576960190181250094826564245564374961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (26550576960190181250094826564245564374961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P00AtanP1 * (q11EdgeS000G028082P00AtanDown ^ 2)) = q11EdgeS000G028082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00AtanDown ^ 2) 1 q11EdgeS000G028082P00AtanP1 q11EdgeS000G028082P00AtanP2 q11EdgeS000G028082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_312da6f8af52e8f6 : q11EdgeS000G028082P00AtanP3 = N3.frac (4326243347704299630288796266115036117657092922059853258079209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanP3_exact : (q11EdgeS000G028082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G028082P00AtanP3 = N3.frac (4326243347704299630288796266115036117657092922059853258079209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_312da6f8af52e8f6
  have hBridge2 : q11EdgeS000G028082P00AtanP2 = N3.frac (26550576960190181250094826564245564374961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9841a524d2db9311
  have hBridge3 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge10 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26550576960190181250094826564245564374961 : Int) * (162943477808073622969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4326243347704299630288796266115036117657092922059853258079209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P00AtanP2 * (q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (4326243347704299630288796266115036117657092922059853258079209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4326243347704299630288796266115036117657092922059853258079209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4326243347704299630288796266115036117657092922059853258079209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P00AtanP2 * (q11EdgeS000G028082P00AtanDown ^ 2)) = q11EdgeS000G028082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00AtanDown ^ 2) 2 q11EdgeS000G028082P00AtanP2 q11EdgeS000G028082P00AtanP3 q11EdgeS000G028082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5aa317117b2602b : q11EdgeS000G028082P00AtanP4 = N3.frac (704933136918981685434019568891596113521124500553977721510397020390257986603751521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanP4_exact : (q11EdgeS000G028082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G028082P00AtanP4 = N3.frac (704933136918981685434019568891596113521124500553977721510397020390257986603751521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5aa317117b2602b
  have hBridge2 : q11EdgeS000G028082P00AtanP3 = N3.frac (4326243347704299630288796266115036117657092922059853258079209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_312da6f8af52e8f6
  have hBridge3 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge10 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4326243347704299630288796266115036117657092922059853258079209 : Int) * (162943477808073622969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (704933136918981685434019568891596113521124500553977721510397020390257986603751521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P00AtanP3 * (q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (704933136918981685434019568891596113521124500553977721510397020390257986603751521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (704933136918981685434019568891596113521124500553977721510397020390257986603751521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (704933136918981685434019568891596113521124500553977721510397020390257986603751521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P00AtanP3 * (q11EdgeS000G028082P00AtanDown ^ 2)) = q11EdgeS000G028082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00AtanDown ^ 2) 3 q11EdgeS000G028082P00AtanP3 q11EdgeS000G028082P00AtanP4 q11EdgeS000G028082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_201d61062a25fa25 : q11EdgeS000G028082P00AtanP5 = N3.frac (114864256951733817024963063416063795055494298140248438801005207117846776332573031583259476381514285849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanP5_exact : (q11EdgeS000G028082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G028082P00AtanP5 = N3.frac (114864256951733817024963063416063795055494298140248438801005207117846776332573031583259476381514285849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_201d61062a25fa25
  have hBridge2 : q11EdgeS000G028082P00AtanP4 = N3.frac (704933136918981685434019568891596113521124500553977721510397020390257986603751521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5aa317117b2602b
  have hBridge3 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge10 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (704933136918981685434019568891596113521124500553977721510397020390257986603751521 : Int) * (162943477808073622969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (114864256951733817024963063416063795055494298140248438801005207117846776332573031583259476381514285849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P00AtanP4 * (q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (114864256951733817024963063416063795055494298140248438801005207117846776332573031583259476381514285849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114864256951733817024963063416063795055494298140248438801005207117846776332573031583259476381514285849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (114864256951733817024963063416063795055494298140248438801005207117846776332573031583259476381514285849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P00AtanP4 * (q11EdgeS000G028082P00AtanDown ^ 2)) = q11EdgeS000G028082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00AtanDown ^ 2) 4 q11EdgeS000G028082P00AtanP4 q11EdgeS000G028082P00AtanP5 q11EdgeS000G028082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fbef2211f4b84b36 : q11EdgeS000G028082P00AtanP6 = N3.frac (18716381503555705589158967039062168188181221196371500169369894362561454643623429211886806552071463511020092397432118065681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanP6_exact : (q11EdgeS000G028082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G028082P00AtanP6 = N3.frac (18716381503555705589158967039062168188181221196371500169369894362561454643623429211886806552071463511020092397432118065681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fbef2211f4b84b36
  have hBridge2 : q11EdgeS000G028082P00AtanP5 = N3.frac (114864256951733817024963063416063795055494298140248438801005207117846776332573031583259476381514285849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_201d61062a25fa25
  have hBridge3 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12764931563 : Int) * (12764931563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (162943477808073622969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P00AtanDown ^ 2) = (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanDown) := pow_two q11EdgeS000G028082P00AtanDown
  have hBridge10 : (q11EdgeS000G028082P00AtanDown ^ 2) = N3.frac (162943477808073622969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114864256951733817024963063416063795055494298140248438801005207117846776332573031583259476381514285849 : Int) * (162943477808073622969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (18716381503555705589158967039062168188181221196371500169369894362561454643623429211886806552071463511020092397432118065681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P00AtanP5 * (q11EdgeS000G028082P00AtanDown ^ 2)) = N3.frac (18716381503555705589158967039062168188181221196371500169369894362561454643623429211886806552071463511020092397432118065681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18716381503555705589158967039062168188181221196371500169369894362561454643623429211886806552071463511020092397432118065681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (18716381503555705589158967039062168188181221196371500169369894362561454643623429211886806552071463511020092397432118065681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P00AtanP5 * (q11EdgeS000G028082P00AtanDown ^ 2)) = q11EdgeS000G028082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P00AtanDown ^ 2) 5 q11EdgeS000G028082P00AtanP5 q11EdgeS000G028082P00AtanP6 q11EdgeS000G028082P00AtanP5_exact hBridge19
def q11EdgeS000G028082P00AtanSeries : QI := ⟨((438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Rat) / (45045 * 2 ^ 507)), ((438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G028082P00AtanShifted : QI := ⟨((438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Rat) / (45045 * 2 ^ 507)), ((438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G028082P00AtanPositive : QI := ⟨((557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721 : Rat) / (859165191650390625 * 2 ^ 507)), ((557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G028082P00AtanValue : QI := ⟨((425395887395 : Rat) / 274877906944), ((850791774791 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_94ff573ff4eaad4a : q11EdgeS000G028082P00AtanSeries.lo = N3.frac (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cf46d2f685f7efa : q11EdgeS000G028082P00AtanSeries.hi = N3.frac (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanSeries_exact : atser q11EdgeS000G028082P00AtanRatio = q11EdgeS000G028082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082P00AtanRatio q11EdgeS000G028082P00AtanDown q11EdgeS000G028082P00AtanUp q11EdgeS000G028082P00AtanH0 q11EdgeS000G028082P00AtanP6 q11EdgeS000G028082P00AtanSeries
    q11EdgeS000G028082P00AtanDown_exact q11EdgeS000G028082P00AtanUp_exact q11EdgeS000G028082P00AtanH0_exact q11EdgeS000G028082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P00AtanDown = N3.frac (12764931563) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G028082P00AtanUp = N3.frac (25529863127) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P00AtanH0 = N3.frac (8736219120016002435988857162920343831943263860103124904364607659626292007946850772969386194381943608261470969804804878397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0876d54bffda7f2e
  have hBridge7 : q11EdgeS000G028082P00AtanP6 = N3.frac (18716381503555705589158967039062168188181221196371500169369894362561454643623429211886806552071463511020092397432118065681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fbef2211f4b84b36
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (12764931563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12764931563 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12764931563 : Int) * (8736219120016002435988857162920343831943263860103124904364607659626292007946850772969386194381943608261470969804804878397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (111517239186376354560239049915260530235184936473067595526655136774475215636895402258327865065402525242382958339269573741306242144511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanH0) = N3.frac (111517239186376354560239049915260530235184936473067595526655136774475215636895402258327865065402525242382958339269573741306242144511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12764931563 : Int) * (18716381503555705589158967039062168188181221196371500169369894362561454643623429211886806552071463511020092397432118065681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (238913328999887623003790808981401324624528994013447183585649610370636477907581628233110111739812227603423175771157584046553903989403 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanP6) = N3.frac (238913328999887623003790808981401324624528994013447183585649610370636477907581628233110111739812227603423175771157584046553903989403) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (238913328999887623003790808981401324624528994013447183585649610370636477907581628233110111739812227603423175771157584046553903989403 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (238913328999887623003790808981401324624528994013447183585649610370636477907581628233110111739812227603423175771157584046553903989403 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanP6) / (13 : Rat)) = N3.frac (238913328999887623003790808981401324624528994013447183585649610370636477907581628233110111739812227603423175771157584046553903989403) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((111517239186376354560239049915260530235184936473067595526655136774475215636895402258327865065402525242382958339269573741306242144511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (238913328999887623003790808981401324624528994013447183585649610370636477907581628233110111739812227603423175771157584046553903989403 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanH0) - ((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanP6) / (13 : Rat))) = N3.frac (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((111517239186376354560239049915260530235184936473067595526655136774475215636895402258327865065402525242382958339269573741306242144511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (238913328999887623003790808981401324624528994013447183585649610370636477907581628233110111739812227603423175771157584046553903989403 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (438152226799789699489044432469946765642931417235352233457595853366522019778837081271498836290378411832508131308411048293108643821199532713788308881130931187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanH0) + ((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanP6) / (13 : Rat))) = N3.frac (438152226799789699489044432469946765642931417235352233457595853366522019778837081271498836290378411832508131308411048293108643821199532713788308881130931187) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25529863127 : Int) * 549755813888 - (12764931563 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G028082P00AtanUp - q11EdgeS000G028082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((438152226799789699489044432469946765642931417235352233457595853366522019778837081271498836290378411832508131308411048293108643821199532713788308881130931187 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanH0) + ((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P00AtanUp - q11EdgeS000G028082P00AtanDown)) = N3.frac (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082P00AtanSeries.lo = N3.frac (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94ff573ff4eaad4a
  have hBridge52 : q11EdgeS000G028082P00AtanSeries.hi = N3.frac (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0cf46d2f685f7efa
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanH0) - ((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanP6) / (13 : Rat))) = q11EdgeS000G028082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanH0) + ((q11EdgeS000G028082P00AtanDown * q11EdgeS000G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P00AtanUp - q11EdgeS000G028082P00AtanDown)) = q11EdgeS000G028082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_72a9086cd5e51614 : q11EdgeS000G028082P00AtanShifted.lo = N3.frac (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff457ccd57129e7c : q11EdgeS000G028082P00AtanShifted.hi = N3.frac (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanShifted_exact : atanS q11EdgeS000G028082P00AtanReduced = q11EdgeS000G028082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082P00AtanReduced q11EdgeS000G028082P00AtanRatio q11EdgeS000G028082P00AtanIndex q11EdgeS000G028082P00AtanSeries q11EdgeS000G028082P00AtanShifted
    q11EdgeS000G028082P00AtanIndex_exact q11EdgeS000G028082P00AtanRatio_exact q11EdgeS000G028082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P00AtanSeries.lo = N3.frac (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94ff573ff4eaad4a
  have hBridge5 : q11EdgeS000G028082P00AtanSeries.hi = N3.frac (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0cf46d2f685f7efa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082P00AtanSeries.lo) = N3.frac (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082P00AtanSeries.hi) = N3.frac (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082P00AtanShifted.lo = N3.frac (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72a9086cd5e51614
  have hBridge17 : q11EdgeS000G028082P00AtanShifted.hi = N3.frac (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff457ccd57129e7c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082P00AtanSeries.lo) = q11EdgeS000G028082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082P00AtanSeries.hi) = q11EdgeS000G028082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3a90272b6a401a98 : q11EdgeS000G028082P00AtanPositive.lo = N3.frac (557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_292f71674867bc85 : q11EdgeS000G028082P00AtanPositive.hi = N3.frac (557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P00AtanPositive_exact : atanP q11EdgeS000G028082P00AtanMagnitude = q11EdgeS000G028082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082P00AtanMagnitude q11EdgeS000G028082P00AtanReduced q11EdgeS000G028082P00AtanShifted q11EdgeS000G028082P00AtanPositive
    q11EdgeS000G028082P00AtanReduced_exact q11EdgeS000G028082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P00AtanMagnitude = N3.frac (10781043565932317819319) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (10781043565932317819319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10530715547882317819318 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082P00AtanShifted.lo = N3.frac (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72a9086cd5e51614
  have hBridge24 : q11EdgeS000G028082P00AtanShifted.hi = N3.frac (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff457ccd57129e7c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (438152226816955124714750471295945794844107342069635144021114362337524305575507597625885596832165422136767774355395228482606173280223635993142989155987112947 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P00AtanShifted.hi) = N3.frac (557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (438152226799789699487388763099977544415515146929111122277947867438008830796588529471630325498478871148852678234054149555816921213105410656345690326484368397 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P00AtanShifted.lo) = N3.frac (557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082P00AtanPositive.lo = N3.frac (557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a90272b6a401a98
  have hBridge46 : q11EdgeS000G028082P00AtanPositive.hi = N3.frac (557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_292f71674867bc85
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P00AtanShifted.hi) = q11EdgeS000G028082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P00AtanShifted.lo) = q11EdgeS000G028082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082P00AtanValue_exact : atanI q11EdgeS000G028082P00AtanArgument = q11EdgeS000G028082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082P00AtanArgument q11EdgeS000G028082P00AtanMagnitude q11EdgeS000G028082P00AtanPositive q11EdgeS000G028082P00AtanValue
    q11EdgeS000G028082P00AtanMagnitude_exact q11EdgeS000G028082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P00AtanArgument = N3.frac (10781043565932317819319) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (10781043565932317819319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781043565932317819319 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P00AtanPositive.lo = N3.frac (557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a90272b6a401a98
  have hBridge10 : q11EdgeS000G028082P00AtanPositive.hi = N3.frac (557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_292f71674867bc85
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701583549580 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115904106272921214795375244050241770649882222512921842521269343397773277642465872246864408688890152911288796931925509876025964671177710165050885546404945742201263275114496 rfl
  have hInt13 : (557106116974115008271229731986460957146178563304199807168488445583408844981783113817465401005243118052791186579167494437455887270130795404967304973156738577969755120413721 : Int) * 1099511627776 < ((1701583549580 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 244080952156477492564839916822803160530778522028117838734284513232818389493883164190432713647097036441400877595725719124487197733874554312701027357070254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G028082P00AtanPositive.lo) = N3.frac (1701583549580) 1099511627776 := root129_rdn_cert (1701583549580 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701583549582 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115904108286681905944805379918128849268200498259304136188515486266289508406126216944744932081292633856235396684308415404551240883082557712654681839585087210190240871350271 rfl
  have hInt17 : (557106116974442412776420192789547896865775968514168898816258175676725529341943464204024412337249145899999856488816124669169386989874425415799287037880950563925104040399847 : Int) * 1099511627776 ≤ (1701583549582 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 244080950142716801415409780954916081912460246281735545067038370364302158730222819492552190254694555496454277843342813595961921521969706765097231063890112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G028082P00AtanPositive.hi) = N3.frac (1701583549582) 1099511627776 := root129_rup_cert (1701583549582 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082P00AtanValue.lo = N3.frac (425395887395) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G028082P00AtanValue.hi = N3.frac (850791774791) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701583549580 : Int) * 274877906944 = (425395887395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082P00AtanPositive.lo) = q11EdgeS000G028082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701583549582 : Int) * 549755813888 = (850791774791 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082P00AtanPositive.hi) = q11EdgeS000G028082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082P00 : EV := ⟨⟨((-464268220027 : Rat) / 1099511627776), ((-464268220023 : Rat) / 1099511627776)⟩, ⟨((1689164507479 : Rat) / 2199023255552), ((1689164507481 : Rat) / 2199023255552)⟩, ⟨((425395887395 : Rat) / 274877906944), ((850791774791 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G028082P00AtU_exact : edge q11EdgeS000G028082P00U q11EdgeS000G028082Y = q11EdgeS000G028082P00 := by
  refine q11Edge082_exact q11EdgeS000G028082P00U q11EdgeS000G028082Y q11EdgeS000G028082P00LogArgument q11EdgeS000G028082P00AtanArgument q11EdgeS000G028082P00LogValue q11EdgeS000G028082P00AtanValue q11EdgeS000G028082P00
    q11EdgeS000G028082P00LogArgument_exact q11EdgeS000G028082P00AtanArgument_exact q11EdgeS000G028082P00LogValue_exact q11EdgeS000G028082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P00U = N3.frac (10781043565932317819319) (5002389890224093405000) := rfl
  have hBridge5 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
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
  have hInt17 : 0 < (5002389890224093405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002389890224093404999 rfl
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (10781043565932317819319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781043565932317819319 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082P00LogValue.lo = N3.frac (1689164507479) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082P00LogValue.hi = N3.frac (1689164507481) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689164507479 : Int) * (2199023255552 : Int) = (1689164507479 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.lo) = N3.frac (1689164507479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689164507481 : Int) * (2199023255552 : Int) = (1689164507481 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.hi) = N3.frac (1689164507481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082P00AtanValue.lo = N3.frac (425395887395) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G028082P00AtanValue.hi = N3.frac (850791774791) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689164507479 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509858748073 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509858748073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781043565932317819319 : Int) * (-509858748073 : Int) * (11000371701940997778290832834560000 : Int) = (-5496809375446723196409134753422287 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5496809375446723196409134753422287) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (425395887395 : Int) * (2148510098035351128572428288 : Int) = (166388295903455199187109375 : Int) * 1000477978044818681 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082P00AtanValue.lo) = N3.frac (166388295903455199187109375) (2148510098035351128572428288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5496809375446723196409134753422287 : Int) * 2148510098035351128572428288 + (166388295903455199187109375 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-4644901300421032576571134753422287 : Int) * 11000371701940997778290832834560000 * 2148510098035351128572428288 := rfl
  have hBridge57 : ((q11EdgeS000G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P00AtanValue.lo)) = N3.frac (-4644901300421032576571134753422287) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689164507481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509858748071 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509858748071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781043565932317819319 : Int) * (-509858748071 : Int) * (11000371701940997778290832834560000 : Int) = (-5496809375425161109277270117783649 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5496809375425161109277270117783649) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (850791774791 : Int) * (4297020196070702257144856576 : Int) = (332776591807301535902421875 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082P00AtanValue.hi) = N3.frac (332776591807301535902421875) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5496809375425161109277270117783649 : Int) * 4297020196070702257144856576 + (332776591807301535902421875 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-4644901300398469177367070117783649 : Int) * 11000371701940997778290832834560000 * 4297020196070702257144856576 := rfl
  have hBridge77 : ((q11EdgeS000G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P00AtanValue.hi)) = N3.frac (-4644901300398469177367070117783649) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-464268220027 : Int) * 11000371701940997778290832834560000 ≤ (-4644901300421032576571134753422287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10738897090994809041795003646476288 rfl
  have hInt80 : (-4644901300421032576571134753422287 : Int) * 1099511627776 < ((-464268220027 : Int)+1) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261474610946188736495829188083711 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P00AtanValue.lo))) = N3.frac (-464268220027) 1099511627776 := root129_rdn_cert (-464268220027 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-464268220023 : Int)-1) * 11000371701940997778290832834560000 < (-4644901300398469177367070117783649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546501772192626033477713842405375 rfl
  have hInt84 : (-4644901300398469177367070117783649 : Int) * 1099511627776 ≤ (-464268220023 : Int) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8453869929748371744813118992154624 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P00AtanValue.hi))) = N3.frac (-464268220023) 1099511627776 := root129_rup_cert (-464268220023 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082P00.g.lo = N3.frac (-464268220027) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-464268220027 : Int) * 1099511627776 = (-464268220027 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P00AtanValue.lo))) = q11EdgeS000G028082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082P00.g.hi = N3.frac (-464268220023) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-464268220023 : Int) * 1099511627776 = (-464268220023 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P00AtanValue.hi))) = q11EdgeS000G028082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082P00.l.lo = N3.frac (1689164507479) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689164507479 : Int) * 2199023255552 = (1689164507479 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.lo) = q11EdgeS000G028082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082P00.l.hi = N3.frac (1689164507481) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689164507481 : Int) * 2199023255552 = (1689164507481 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P00LogValue.hi) = q11EdgeS000G028082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082P00.a.lo = N3.frac (425395887395) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425395887395 : Int) * 274877906944 = (425395887395 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G028082P00AtanValue.lo = q11EdgeS000G028082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082P00.a.hi = N3.frac (850791774791) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (850791774791 : Int) * 549755813888 = (850791774791 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G028082P00AtanValue.hi = q11EdgeS000G028082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082P00_exact : edge (q11EdgeS000G028082X - pinnedEdge 0) q11EdgeS000G028082Y = q11EdgeS000G028082P00 := by
  rw [q11EdgeS000G028082P00U_exact]
  exact q11EdgeS000G028082P00AtU_exact

end Li2Lean.P0.Q11Data
end
