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
def q11EdgeS000G028082P08U : Rat := ((5778653675708224414319 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082P08LogArgument : Rat := ((33455502420397013980362505765687490572233761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082P08AtanArgument : Rat := ((5778653675708224414319 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082P08U_exact : q11EdgeS000G028082X - pinnedEdge 8 = q11EdgeS000G028082P08U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 32 - (40 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (5778653675708224414319 : Int) * 5002389890224093405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G028082X - pinnedEdge 8) = N3.frac (5778653675708224414319) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082P08U = N3.frac (5778653675708224414319) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5778653675708224414319 : Int) * 5002389890224093405000 = (5778653675708224414319 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X - pinnedEdge 8) = q11EdgeS000G028082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082P08LogArgument_exact : q11EdgeS000G028082P08U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082P08LogArgument := by
  have hBridge1 : q11EdgeS000G028082P08U = N3.frac (5778653675708224414319) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5778653675708224414319 : Int) * (5778653675708224414319 : Int) * (25023904613816217267225568754164494025000000 : Int) = (33392838303776172854560005765687490572233761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082P08U * q11EdgeS000G028082P08U) = N3.frac (33392838303776172854560005765687490572233761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08U ^ 2) = (q11EdgeS000G028082P08U * q11EdgeS000G028082P08U) := pow_two q11EdgeS000G028082P08U
  have hBridge8 : (q11EdgeS000G028082P08U ^ 2) = N3.frac (33392838303776172854560005765687490572233761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33392838303776172854560005765687490572233761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (33455502420397013980362505765687490572233761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082P08U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (33455502420397013980362505765687490572233761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082P08LogArgument = N3.frac (33455502420397013980362505765687490572233761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33455502420397013980362505765687490572233761 : Int) * 25023904613816217267225568754164494025000000 = (33455502420397013980362505765687490572233761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082P08U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082P08AtanArgument_exact : q11EdgeS000G028082P08U / q11EdgeS000G028082Y = q11EdgeS000G028082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G028082P08U = N3.frac (5778653675708224414319) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5778653675708224414319 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (5778653675708224414319 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082P08U / q11EdgeS000G028082Y) = N3.frac (5778653675708224414319) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082P08AtanArgument = N3.frac (5778653675708224414319) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5778653675708224414319 : Int) * 250328018050000000000 = (5778653675708224414319 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082P08U / q11EdgeS000G028082Y) = q11EdgeS000G028082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082P08LogK : Int := 1
def q11EdgeS000G028082P08LogDown : Rat := ((22968484093 : Rat) / 34359738368)
def q11EdgeS000G028082P08LogUp : Rat := ((734991490977 : Rat) / 1099511627776)
def q11EdgeS000G028082P08LogY : Rat := ((-11391254275 : Rat) / 57328222461)
theorem q11EdgeS000G028082P08LogK_exact : logRed q11EdgeS000G028082P08LogArgument = q11EdgeS000G028082P08LogK := by
  have hBridge1 : q11EdgeS000G028082P08LogArgument = N3.frac (33455502420397013980362505765687490572233761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11184992077233138143219056642997128267287841 : Int) * 33455502420397013980362505765687490572233761 + (-14953682700076763765721518393533740334570021 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082P08LogArgument.num = (33455502420397013980362505765687490572233761 : Int) ∧ q11EdgeS000G028082P08LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (11184992077233138143219056642997128267287841) (-14953682700076763765721518393533740334570021) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33455502420397013980362505765687490572233761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33455502420397013980362505765687490572233761 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33455502420397013980362505765687490572233761 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33455502420397013980362505765687490572233761 : Int) * 1 * (25023904613816217267225568754164494025000000 : Int) = (33455502420397013980362505765687490572233761 : Int) * 25023904613816217267225568754164494025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082P08LogArgument / pow2z (0 : Int)) = N3.frac (33455502420397013980362505765687490572233761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt41 : (4 : Int) * 25023904613816217267225568754164494025000000 < (33455502420397013980362505765687490572233761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270888805926172872185242280404495616701282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G028082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G028082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33455502420397013980362505765687490572233761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G028082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G028082P08LogDown_exact : rdn (q11EdgeS000G028082P08LogArgument / pow2z q11EdgeS000G028082P08LogK) = q11EdgeS000G028082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P08LogArgument = N3.frac (33455502420397013980362505765687490572233761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50047809227632434534451137508328988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33455502420397013980362505765687490572233761 : Int) * 1 * (50047809227632434534451137508328988050000000 : Int) = (33455502420397013980362505765687490572233761 : Int) * 25023904613816217267225568754164494025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P08LogArgument / pow2z q11EdgeS000G028082P08LogK) = N3.frac (33455502420397013980362505765687490572233761) (50047809227632434534451137508328988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50047809227632434534451137508328988050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734991490976 : Int) * 50047809227632434534451137508328988050000000 ≤ (33455502420397013980362505765687490572233761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14654668745253617923317461606609428692545536 rfl
  have hInt18 : (33455502420397013980362505765687490572233761 : Int) * 1099511627776 < ((734991490976 : Int)+1) * 50047809227632434534451137508328988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35393140482378816611133675901719559357454463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082P08LogArgument / pow2z q11EdgeS000G028082P08LogK)) = N3.frac (734991490976) 1099511627776 := root129_rdn_cert (734991490976 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P08LogDown = N3.frac (22968484093) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734991490976 : Int) * 34359738368 = (22968484093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082P08LogArgument / pow2z q11EdgeS000G028082P08LogK)) = q11EdgeS000G028082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P08LogUp_exact : rup (q11EdgeS000G028082P08LogArgument / pow2z q11EdgeS000G028082P08LogK) = q11EdgeS000G028082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P08LogArgument = N3.frac (33455502420397013980362505765687490572233761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50047809227632434534451137508328988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33455502420397013980362505765687490572233761 : Int) * 1 * (50047809227632434534451137508328988050000000 : Int) = (33455502420397013980362505765687490572233761 : Int) * 25023904613816217267225568754164494025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P08LogArgument / pow2z q11EdgeS000G028082P08LogK) = N3.frac (33455502420397013980362505765687490572233761) (50047809227632434534451137508328988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50047809227632434534451137508328988050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734991490977 : Int)-1) * 50047809227632434534451137508328988050000000 < (33455502420397013980362505765687490572233761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14654668745253617923317461606609428692545535 rfl
  have hInt18 : (33455502420397013980362505765687490572233761 : Int) * 1099511627776 ≤ (734991490977 : Int) * 50047809227632434534451137508328988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35393140482378816611133675901719559357454464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082P08LogArgument / pow2z q11EdgeS000G028082P08LogK)) = N3.frac (734991490977) 1099511627776 := root129_rup_cert (734991490977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P08LogUp = N3.frac (734991490977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734991490977 : Int) * 1099511627776 = (734991490977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082P08LogArgument / pow2z q11EdgeS000G028082P08LogK)) = q11EdgeS000G028082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P08LogY_exact : logCoordinate q11EdgeS000G028082P08LogDown = q11EdgeS000G028082P08LogY := by
  have hBridge1 : q11EdgeS000G028082P08LogDown = N3.frac (22968484093) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((22968484093 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-11391254275 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082P08LogDown - (1 : Rat)) = N3.frac (-11391254275) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((22968484093 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57328222461 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082P08LogDown + (1 : Rat)) = N3.frac (57328222461) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-11391254275 : Int) * 34359738368 * (57328222461 : Int) = (-11391254275 : Int) * 34359738368 * (57328222461 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082P08LogDown - (1 : Rat)) / (q11EdgeS000G028082P08LogDown + (1 : Rat))) = N3.frac (-11391254275) (57328222461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082P08LogDown = ((q11EdgeS000G028082P08LogDown - (1 : Rat)) / (q11EdgeS000G028082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082P08LogDown = N3.frac (-11391254275) (57328222461) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt23 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-11391254275 : Int) * 57328222461 = (-11391254275 : Int) * 57328222461 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082P08LogDown = q11EdgeS000G028082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082P08LogH0 : Rat := ((9974018138855026275273324065943517833148263957616674973037062203701117530675939504802984929751899052026700884 : Rat) / 9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759)
def q11EdgeS000G028082P08LogH1 : Rat := ((1022484252932965482376931778043456607326591547861778179251003872116425660287150145649893 : Rat) / 2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679)
def q11EdgeS000G028082P08LogH2 : Rat := ((937640108181991481292252780991302822295915192307822950525079553824 : Rat) / 4555649795584418252320522310550903727756129396478191242105769690995)
def q11EdgeS000G028082P08LogH3 : Rat := ((40860066854690589855902321413582107695335117 : Rat) / 277232010715536388747865940604685871426188319)
def q11EdgeS000G028082P08LogH4 : Rat := ((1382208224501344660828 : Rat) / 12050591998638984620577)
def q11EdgeS000G028082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P08LogP1 : Rat := ((129760673957705775625 : Rat) / 3286525090537904896521)
def q11EdgeS000G028082P08LogP2 : Rat := ((16837832505958021879374343915482844140625 : Rat) / 10801247170735183977189582101481267717903441)
def q11EdgeS000G028082P08LogP3 : Rat := ((2184888493960078868778704463083435204944603334703252197265625 : Rat) / 35498569835722739628471602419877171904593216076453438250174828761)
def q11EdgeS000G028082P08LogP4 : Rat := ((283512603498696598907978840007691961645475148470040432225855884557885894775390625 : Rat) / 116666940443314816606637131934530683467739774225925925404168551936115068064844599640481)
def q11EdgeS000G028082P08LogP5 : Rat := ((36788786505494683130292714282872837090461453764004895160000051801215136263242442404003238677978515625 : Rat) / 383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601)
def q11EdgeS000G028082P08LogP6 : Rat := ((4773737731039141595455848123952878579842886219940313237477433227265196384627964880985865624979433770146429538726806640625 : Rat) / 1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121)
theorem q11EdgeS000G028082P08LogH6_exact : hsum (q11EdgeS000G028082P08LogY ^ 2) 6 0 = q11EdgeS000G028082P08LogH6 := by
  have hBridge1 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt2 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge6 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge8 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082P08LogH5_exact : hsum (q11EdgeS000G028082P08LogY ^ 2) 5 1 = q11EdgeS000G028082P08LogH5 := by
  have hBridge1 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt2 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge6 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge8 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129760673957705775625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3286525090537904896521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH6)) = q11EdgeS000G028082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 5 0 q11EdgeS000G028082P08LogH6 q11EdgeS000G028082P08LogH5 q11EdgeS000G028082P08LogH6_exact hBridge32
theorem q11EdgeS000G028082P08LogH4_exact : hsum (q11EdgeS000G028082P08LogY ^ 2) 4 2 = q11EdgeS000G028082P08LogH4 := by
  have hBridge1 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt2 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge6 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge8 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P08LogH4 = N3.frac (1382208224501344660828) (12050591998638984620577) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36151775995916953861731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129760673957705775625 : Int) * (1 : Int) * (36151775995916953861731 : Int) = (129760673957705775625 : Int) * 3286525090537904896521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH5) = N3.frac (129760673957705775625) (36151775995916953861731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36151775995916953861731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12050591998638984620577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36151775995916953861731 + (129760673957705775625 : Int) * 9) * (12050591998638984620577 : Int) = (1382208224501344660828 : Int) * 9 * 36151775995916953861731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH5)) = N3.frac (1382208224501344660828) (12050591998638984620577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12050591998638984620577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12050591998638984620577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1382208224501344660828 : Int) * 12050591998638984620577 = (1382208224501344660828 : Int) * 12050591998638984620577 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH5)) = q11EdgeS000G028082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 4 1 q11EdgeS000G028082P08LogH5 q11EdgeS000G028082P08LogH4 q11EdgeS000G028082P08LogH5_exact hBridge32
theorem q11EdgeS000G028082P08LogH3_exact : hsum (q11EdgeS000G028082P08LogY ^ 2) 3 3 = q11EdgeS000G028082P08LogH3 := by
  have hBridge1 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt2 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge6 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge8 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P08LogH3 = N3.frac (40860066854690589855902321413582107695335117) (277232010715536388747865940604685871426188319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P08LogH4 = N3.frac (1382208224501344660828) (12050591998638984620577) := rfl
  have hInt19 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12050591998638984620577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39604572959362341249695134372097981632312617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129760673957705775625 : Int) * (1382208224501344660828 : Int) * (39604572959362341249695134372097981632312617 : Int) = (179356270761178372315312434497732294717500 : Int) * 3286525090537904896521 * 12050591998638984620577 := rfl
  have hBridge23 : ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH4) = N3.frac (179356270761178372315312434497732294717500) (39604572959362341249695134372097981632312617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39604572959362341249695134372097981632312617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277232010715536388747865940604685871426188319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39604572959362341249695134372097981632312617 + (179356270761178372315312434497732294717500 : Int) * 7) * (277232010715536388747865940604685871426188319 : Int) = (40860066854690589855902321413582107695335117 : Int) * 7 * 39604572959362341249695134372097981632312617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH4)) = N3.frac (40860066854690589855902321413582107695335117) (277232010715536388747865940604685871426188319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277232010715536388747865940604685871426188319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277232010715536388747865940604685871426188319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40860066854690589855902321413582107695335117 : Int) * 277232010715536388747865940604685871426188319 = (40860066854690589855902321413582107695335117 : Int) * 277232010715536388747865940604685871426188319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH4)) = q11EdgeS000G028082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 3 2 q11EdgeS000G028082P08LogH4 q11EdgeS000G028082P08LogH3 q11EdgeS000G028082P08LogH4_exact hBridge32
theorem q11EdgeS000G028082P08LogH2_exact : hsum (q11EdgeS000G028082P08LogY ^ 2) 2 4 = q11EdgeS000G028082P08LogH2 := by
  have hBridge1 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt2 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge6 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge8 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P08LogH2 = N3.frac (937640108181991481292252780991302822295915192307822950525079553824) (4555649795584418252320522310550903727756129396478191242105769690995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P08LogH3 = N3.frac (40860066854690589855902321413582107695335117) (277232010715536388747865940604685871426188319) := rfl
  have hInt19 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277232010715536388747865940604685871426188319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (911129959116883650464104462110180745551225879295638248421153938199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129760673957705775625 : Int) * (40860066854690589855902321413582107695335117 : Int) * (911129959116883650464104462110180745551225879295638248421153938199 : Int) = (5302029813021566165629663776224415348937862602436940420785123125 : Int) * 3286525090537904896521 * 277232010715536388747865940604685871426188319 := rfl
  have hBridge23 : ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH3) = N3.frac (5302029813021566165629663776224415348937862602436940420785123125) (911129959116883650464104462110180745551225879295638248421153938199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (911129959116883650464104462110180745551225879295638248421153938199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4555649795584418252320522310550903727756129396478191242105769690995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 911129959116883650464104462110180745551225879295638248421153938199 + (5302029813021566165629663776224415348937862602436940420785123125 : Int) * 5) * (4555649795584418252320522310550903727756129396478191242105769690995 : Int) = (937640108181991481292252780991302822295915192307822950525079553824 : Int) * 5 * 911129959116883650464104462110180745551225879295638248421153938199 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH3)) = N3.frac (937640108181991481292252780991302822295915192307822950525079553824) (4555649795584418252320522310550903727756129396478191242105769690995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4555649795584418252320522310550903727756129396478191242105769690995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4555649795584418252320522310550903727756129396478191242105769690995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (937640108181991481292252780991302822295915192307822950525079553824 : Int) * 4555649795584418252320522310550903727756129396478191242105769690995 = (937640108181991481292252780991302822295915192307822950525079553824 : Int) * 4555649795584418252320522310550903727756129396478191242105769690995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH3)) = q11EdgeS000G028082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 2 3 q11EdgeS000G028082P08LogH3 q11EdgeS000G028082P08LogH2 q11EdgeS000G028082P08LogH3_exact hBridge32
theorem q11EdgeS000G028082P08LogH1_exact : hsum (q11EdgeS000G028082P08LogY ^ 2) 1 5 = q11EdgeS000G028082P08LogH1 := by
  have hBridge1 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt2 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge6 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge8 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P08LogH1 = N3.frac (1022484252932965482376931778043456607326591547861778179251003872116425660287150145649893) (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P08LogH2 = N3.frac (937640108181991481292252780991302822295915192307822950525079553824) (4555649795584418252320522310550903727756129396478191242105769690995) := rfl
  have hInt19 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4555649795584418252320522310550903727756129396478191242105769690995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129760673957705775625 : Int) * (937640108181991481292252780991302822295915192307822950525079553824 : Int) * (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 : Int) = (24333762473494273631258538159138537658151257262189706348672927774107855732368570948000 : Int) * 3286525090537904896521 * 4555649795584418252320522310550903727756129396478191242105769690995 := rfl
  have hBridge23 : ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH2) = N3.frac (24333762473494273631258538159138537658151257262189706348672927774107855732368570948000) (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 + (24333762473494273631258538159138537658151257262189706348672927774107855732368570948000 : Int) * 3) * (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 : Int) = (1022484252932965482376931778043456607326591547861778179251003872116425660287150145649893 : Int) * 3 * 2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH2)) = N3.frac (1022484252932965482376931778043456607326591547861778179251003872116425660287150145649893) (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1022484252932965482376931778043456607326591547861778179251003872116425660287150145649893 : Int) * 2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 = (1022484252932965482376931778043456607326591547861778179251003872116425660287150145649893 : Int) * 2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH2)) = q11EdgeS000G028082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 1 4 q11EdgeS000G028082P08LogH2 q11EdgeS000G028082P08LogH1 q11EdgeS000G028082P08LogH2_exact hBridge32
theorem q11EdgeS000G028082P08LogH0_exact : hsum (q11EdgeS000G028082P08LogY ^ 2) 0 6 = q11EdgeS000G028082P08LogH0 := by
  have hBridge1 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt2 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge6 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge8 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P08LogH0 = N3.frac (9974018138855026275273324065943517833148263957616674973037062203701117530675939504802984929751899052026700884) (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P08LogH1 = N3.frac (1022484252932965482376931778043456607326591547861778179251003872116425660287150145649893) (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679) := rfl
  have hInt19 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129760673957705775625 : Int) * (1022484252932965482376931778043456607326591547861778179251003872116425660287150145649893 : Int) * (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 : Int) = (132678245771722899398514695625157269711814205122400463548858479822716272938469723439536028518451495263258125 : Int) * 3286525090537904896521 * 2994451471378413626237019719652954209005320871798765418706992833026953413664344724105679 := rfl
  have hBridge23 : ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH1) = N3.frac (132678245771722899398514695625157269711814205122400463548858479822716272938469723439536028518451495263258125) (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 + (132678245771722899398514695625157269711814205122400463548858479822716272938469723439536028518451495263258125 : Int) * 1) * (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 : Int) = (9974018138855026275273324065943517833148263957616674973037062203701117530675939504802984929751899052026700884 : Int) * 1 * 9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH1)) = N3.frac (9974018138855026275273324065943517833148263957616674973037062203701117530675939504802984929751899052026700884) (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9974018138855026275273324065943517833148263957616674973037062203701117530675939504802984929751899052026700884 : Int) * 9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 = (9974018138855026275273324065943517833148263957616674973037062203701117530675939504802984929751899052026700884 : Int) * 9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P08LogY ^ 2) * q11EdgeS000G028082P08LogH1)) = q11EdgeS000G028082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 0 5 q11EdgeS000G028082P08LogH1 q11EdgeS000G028082P08LogH0 q11EdgeS000G028082P08LogH1_exact hBridge32
theorem q11EdgeS000G028082P08LogP0_exact : (q11EdgeS000G028082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P08LogP0 := by
  have hBridge1 : q11EdgeS000G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082P08LogP1_exact : (q11EdgeS000G028082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P08LogP1 := by
  have hBridge1 : q11EdgeS000G028082P08LogP1 = N3.frac (129760673957705775625) (3286525090537904896521) := rfl
  have hBridge2 : q11EdgeS000G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt4 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge8 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge10 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (129760673957705775625 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 1 * 3286525090537904896521 := rfl
  have hBridge15 : (q11EdgeS000G028082P08LogP0 * (q11EdgeS000G028082P08LogY ^ 2)) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129760673957705775625 : Int) * 3286525090537904896521 = (129760673957705775625 : Int) * 3286525090537904896521 := rfl
  have hBridge19 : (q11EdgeS000G028082P08LogP0 * (q11EdgeS000G028082P08LogY ^ 2)) = q11EdgeS000G028082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 0 q11EdgeS000G028082P08LogP0 q11EdgeS000G028082P08LogP1 q11EdgeS000G028082P08LogP0_exact hBridge19
theorem q11EdgeS000G028082P08LogP2_exact : (q11EdgeS000G028082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P08LogP2 := by
  have hBridge1 : q11EdgeS000G028082P08LogP2 = N3.frac (16837832505958021879374343915482844140625) (10801247170735183977189582101481267717903441) := rfl
  have hBridge2 : q11EdgeS000G028082P08LogP1 = N3.frac (129760673957705775625) (3286525090537904896521) := rfl
  have hBridge3 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt4 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge8 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge10 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge9.trans hBridge8
  have hInt11 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10801247170735183977189582101481267717903441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129760673957705775625 : Int) * (129760673957705775625 : Int) * (10801247170735183977189582101481267717903441 : Int) = (16837832505958021879374343915482844140625 : Int) * 3286525090537904896521 * 3286525090537904896521 := rfl
  have hBridge15 : (q11EdgeS000G028082P08LogP1 * (q11EdgeS000G028082P08LogY ^ 2)) = N3.frac (16837832505958021879374343915482844140625) (10801247170735183977189582101481267717903441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10801247170735183977189582101481267717903441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10801247170735183977189582101481267717903441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16837832505958021879374343915482844140625 : Int) * 10801247170735183977189582101481267717903441 = (16837832505958021879374343915482844140625 : Int) * 10801247170735183977189582101481267717903441 := rfl
  have hBridge19 : (q11EdgeS000G028082P08LogP1 * (q11EdgeS000G028082P08LogY ^ 2)) = q11EdgeS000G028082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 1 q11EdgeS000G028082P08LogP1 q11EdgeS000G028082P08LogP2 q11EdgeS000G028082P08LogP1_exact hBridge19
theorem q11EdgeS000G028082P08LogP3_exact : (q11EdgeS000G028082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P08LogP3 := by
  have hBridge1 : q11EdgeS000G028082P08LogP3 = N3.frac (2184888493960078868778704463083435204944603334703252197265625) (35498569835722739628471602419877171904593216076453438250174828761) := rfl
  have hBridge2 : q11EdgeS000G028082P08LogP2 = N3.frac (16837832505958021879374343915482844140625) (10801247170735183977189582101481267717903441) := rfl
  have hBridge3 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt4 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge8 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge10 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge9.trans hBridge8
  have hInt11 : (10801247170735183977189582101481267717903441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35498569835722739628471602419877171904593216076453438250174828761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16837832505958021879374343915482844140625 : Int) * (129760673957705775625 : Int) * (35498569835722739628471602419877171904593216076453438250174828761 : Int) = (2184888493960078868778704463083435204944603334703252197265625 : Int) * 10801247170735183977189582101481267717903441 * 3286525090537904896521 := rfl
  have hBridge15 : (q11EdgeS000G028082P08LogP2 * (q11EdgeS000G028082P08LogY ^ 2)) = N3.frac (2184888493960078868778704463083435204944603334703252197265625) (35498569835722739628471602419877171904593216076453438250174828761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35498569835722739628471602419877171904593216076453438250174828761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35498569835722739628471602419877171904593216076453438250174828761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2184888493960078868778704463083435204944603334703252197265625 : Int) * 35498569835722739628471602419877171904593216076453438250174828761 = (2184888493960078868778704463083435204944603334703252197265625 : Int) * 35498569835722739628471602419877171904593216076453438250174828761 := rfl
  have hBridge19 : (q11EdgeS000G028082P08LogP2 * (q11EdgeS000G028082P08LogY ^ 2)) = q11EdgeS000G028082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 2 q11EdgeS000G028082P08LogP2 q11EdgeS000G028082P08LogP3 q11EdgeS000G028082P08LogP2_exact hBridge19
theorem q11EdgeS000G028082P08LogP4_exact : (q11EdgeS000G028082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P08LogP4 := by
  have hBridge1 : q11EdgeS000G028082P08LogP4 = N3.frac (283512603498696598907978840007691961645475148470040432225855884557885894775390625) (116666940443314816606637131934530683467739774225925925404168551936115068064844599640481) := rfl
  have hBridge2 : q11EdgeS000G028082P08LogP3 = N3.frac (2184888493960078868778704463083435204944603334703252197265625) (35498569835722739628471602419877171904593216076453438250174828761) := rfl
  have hBridge3 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt4 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge8 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge10 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge9.trans hBridge8
  have hInt11 : (35498569835722739628471602419877171904593216076453438250174828761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116666940443314816606637131934530683467739774225925925404168551936115068064844599640481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2184888493960078868778704463083435204944603334703252197265625 : Int) * (129760673957705775625 : Int) * (116666940443314816606637131934530683467739774225925925404168551936115068064844599640481 : Int) = (283512603498696598907978840007691961645475148470040432225855884557885894775390625 : Int) * 35498569835722739628471602419877171904593216076453438250174828761 * 3286525090537904896521 := rfl
  have hBridge15 : (q11EdgeS000G028082P08LogP3 * (q11EdgeS000G028082P08LogY ^ 2)) = N3.frac (283512603498696598907978840007691961645475148470040432225855884557885894775390625) (116666940443314816606637131934530683467739774225925925404168551936115068064844599640481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (116666940443314816606637131934530683467739774225925925404168551936115068064844599640481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (116666940443314816606637131934530683467739774225925925404168551936115068064844599640481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283512603498696598907978840007691961645475148470040432225855884557885894775390625 : Int) * 116666940443314816606637131934530683467739774225925925404168551936115068064844599640481 = (283512603498696598907978840007691961645475148470040432225855884557885894775390625 : Int) * 116666940443314816606637131934530683467739774225925925404168551936115068064844599640481 := rfl
  have hBridge19 : (q11EdgeS000G028082P08LogP3 * (q11EdgeS000G028082P08LogY ^ 2)) = q11EdgeS000G028082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 3 q11EdgeS000G028082P08LogP3 q11EdgeS000G028082P08LogP4 q11EdgeS000G028082P08LogP3_exact hBridge19
theorem q11EdgeS000G028082P08LogP5_exact : (q11EdgeS000G028082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P08LogP5 := by
  have hBridge1 : q11EdgeS000G028082P08LogP5 = N3.frac (36788786505494683130292714282872837090461453764004895160000051801215136263242442404003238677978515625) (383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601) := rfl
  have hBridge2 : q11EdgeS000G028082P08LogP4 = N3.frac (283512603498696598907978840007691961645475148470040432225855884557885894775390625) (116666940443314816606637131934530683467739774225925925404168551936115068064844599640481) := rfl
  have hBridge3 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt4 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge8 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge10 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge9.trans hBridge8
  have hInt11 : (116666940443314816606637131934530683467739774225925925404168551936115068064844599640481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283512603498696598907978840007691961645475148470040432225855884557885894775390625 : Int) * (129760673957705775625 : Int) * (383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601 : Int) = (36788786505494683130292714282872837090461453764004895160000051801215136263242442404003238677978515625 : Int) * 116666940443314816606637131934530683467739774225925925404168551936115068064844599640481 * 3286525090537904896521 := rfl
  have hBridge15 : (q11EdgeS000G028082P08LogP4 * (q11EdgeS000G028082P08LogY ^ 2)) = N3.frac (36788786505494683130292714282872837090461453764004895160000051801215136263242442404003238677978515625) (383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36788786505494683130292714282872837090461453764004895160000051801215136263242442404003238677978515625 : Int) * 383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601 = (36788786505494683130292714282872837090461453764004895160000051801215136263242442404003238677978515625 : Int) * 383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601 := rfl
  have hBridge19 : (q11EdgeS000G028082P08LogP4 * (q11EdgeS000G028082P08LogY ^ 2)) = q11EdgeS000G028082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 4 q11EdgeS000G028082P08LogP4 q11EdgeS000G028082P08LogP5 q11EdgeS000G028082P08LogP4_exact hBridge19
theorem q11EdgeS000G028082P08LogP6_exact : (q11EdgeS000G028082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P08LogP6 := by
  have hBridge1 : q11EdgeS000G028082P08LogP6 = N3.frac (4773737731039141595455848123952878579842886219940313237477433227265196384627964880985865624979433770146429538726806640625) (1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121) := rfl
  have hBridge2 : q11EdgeS000G028082P08LogP5 = N3.frac (36788786505494683130292714282872837090461453764004895160000051801215136263242442404003238677978515625) (383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601) := rfl
  have hBridge3 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hInt4 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge8 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge10 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge9.trans hBridge8
  have hInt11 : (383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36788786505494683130292714282872837090461453764004895160000051801215136263242442404003238677978515625 : Int) * (129760673957705775625 : Int) * (1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121 : Int) = (4773737731039141595455848123952878579842886219940313237477433227265196384627964880985865624979433770146429538726806640625 : Int) * 383428827003245586073044520921494567406614925421854851019020924306950698353407913559614892255848606107666601 * 3286525090537904896521 := rfl
  have hBridge15 : (q11EdgeS000G028082P08LogP5 * (q11EdgeS000G028082P08LogY ^ 2)) = N3.frac (4773737731039141595455848123952878579842886219940313237477433227265196384627964880985865624979433770146429538726806640625) (1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4773737731039141595455848123952878579842886219940313237477433227265196384627964880985865624979433770146429538726806640625 : Int) * 1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121 = (4773737731039141595455848123952878579842886219940313237477433227265196384627964880985865624979433770146429538726806640625 : Int) * 1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121 := rfl
  have hBridge19 : (q11EdgeS000G028082P08LogP5 * (q11EdgeS000G028082P08LogY ^ 2)) = q11EdgeS000G028082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08LogY ^ 2) 5 q11EdgeS000G028082P08LogP5 q11EdgeS000G028082P08LogP6 q11EdgeS000G028082P08LogP5_exact hBridge19
def q11EdgeS000G028082P08LogPositive : QI := ⟨((19955085729 : Rat) / 68719476736), ((319281375113 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P08LogPositive_exact : logPos q11EdgeS000G028082P08LogArgument q11EdgeS000G028082P08LogK = q11EdgeS000G028082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082P08LogArgument q11EdgeS000G028082P08LogK q11EdgeS000G028082P08LogDown q11EdgeS000G028082P08LogUp q11EdgeS000G028082P08LogY q11EdgeS000G028082P08LogH0 q11EdgeS000G028082P08LogP6 q11EdgeS000G028082P08LogPositive
    q11EdgeS000G028082P08LogDown_exact q11EdgeS000G028082P08LogUp_exact q11EdgeS000G028082P08LogY_exact q11EdgeS000G028082P08LogH0_exact q11EdgeS000G028082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P08LogDown = N3.frac (22968484093) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G028082P08LogUp = N3.frac (734991490977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P08LogY = N3.frac (-11391254275) (57328222461) := rfl
  have hBridge7 : q11EdgeS000G028082P08LogH0 = N3.frac (9974018138855026275273324065943517833148263957616674973037062203701117530675939504802984929751899052026700884) (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759) := rfl
  have hBridge8 : q11EdgeS000G028082P08LogP6 = N3.frac (4773737731039141595455848123952878579842886219940313237477433227265196384627964880985865624979433770146429538726806640625) (1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (22968484093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22968484092 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57328222461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57328222460 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-11391254275 : Int) * 1 < (0 : Int) * 57328222461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11391254274 rfl
  have hBridge16 : q11EdgeS000G028082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082P08LogY) = N3.frac (11391254275) (57328222461) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11391254275) (57328222461))
  have hInt18 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-11391254275 : Int) * (9974018138855026275273324065943517833148263957616674973037062203701117530675939504802984929751899052026700884 : Int) * (564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 : Int) = (-113616576763159861663444579559639479425388898516029367597893944561351275893589739523728385113796894765767603859011279100 : Int) * 57328222461 * 9841339893083303375874809370318360563436449752494274509488203723878401257737469781363448901233447556763442759 := rfl
  have hBridge22 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0) = N3.frac (-113616576763159861663444579559639479425388898516029367597893944561351275893589739523728385113796894765767603859011279100) (564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-113616576763159861663444579559639479425388898516029367597893944561351275893589739523728385113796894765767603859011279100 : Int) * (564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 : Int) = (-227233153526319723326889159119278958850777797032058735195787889122702551787179479047456770227593789531535207718022558200 : Int) * 1 * 564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) = N3.frac (-227233153526319723326889159119278958850777797032058735195787889122702551787179479047456770227593789531535207718022558200) (564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72242071270647846738089810692132501357953575723402651798798898180599485358932587122068378013921570370622522356795750531799317353662363412781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11391254275 : Int) * (4773737731039141595455848123952878579842886219940313237477433227265196384627964880985865624979433770146429538726806640625 : Int) * (72242071270647846738089810692132501357953575723402651798798898180599485358932587122068378013921570370622522356795750531799317353662363412781 : Int) = (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875 : Int) * 57328222461 * 1260148460381684373573164618203292827854238739212923663002161300879052653223560883957064122967480304597866334266905581595672795121 := rfl
  have hBridge32 : ((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) = N3.frac (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875) (72242071270647846738089810692132501357953575723402651798798898180599485358932587122068378013921570370622522356795750531799317353662363412781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (57328222461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-11391254275 : Int) * (-11391254275 : Int) * (3286525090537904896521 : Int) = (129760673957705775625 : Int) * 57328222461 * 57328222461 := rfl
  have hBridge37 : (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) = N3.frac (129760673957705775625) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082P08LogY ^ 2) = (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogY) := pow_two q11EdgeS000G028082P08LogY
  have hBridge39 : (q11EdgeS000G028082P08LogY ^ 2) = N3.frac (129760673957705775625) (3286525090537904896521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3286525090537904896521 - (129760673957705775625 : Int) * 1) * (3286525090537904896521 : Int) = (3156764416580199120896 : Int) * 1 * 3286525090537904896521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2)) = N3.frac (3156764416580199120896) (3286525090537904896521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (72242071270647846738089810692132501357953575723402651798798898180599485358932587122068378013921570370622522356795750531799317353662363412781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3286525090537904896521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (69389763864515855663709726362193604501553611574301702736483948105419578611841774068062215766327620563798156327804048645260804579288107974656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3156764416580199120896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875 : Int) * 3286525090537904896521 * (69389763864515855663709726362193604501553611574301702736483948105419578611841774068062215766327620563798156327804048645260804579288107974656 : Int) = (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875 : Int) * 72242071270647846738089810692132501357953575723402651798798898180599485358932587122068378013921570370622522356795750531799317353662363412781 * (3156764416580199120896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))) = N3.frac (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875) (69389763864515855663709726362193604501553611574301702736483948105419578611841774068062215766327620563798156327804048645260804579288107974656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69389763864515855663709726362193604501553611574301702736483948105419578611841774068062215766327620563798156327804048645260804579288107974656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34694881932257927831854863181096802250776805787150851368241974052709789305920887034031107883163810281899078163902024322630402289644053987328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875 : Int) * (34694881932257927831854863181096802250776805787150851368241974052709789305920887034031107883163810281899078163902024322630402289644053987328 : Int) = (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875 : Int) * 1 * 69389763864515855663709726362193604501553611574301702736483948105419578611841774068062215766327620563798156327804048645260804579288107974656 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2)))) = N3.frac (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875) (34694881932257927831854863181096802250776805787150851368241974052709789305920887034031107883163810281899078163902024322630402289644053987328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G028082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G028082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G028082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734991490977 : Int) * 34359738368 - (22968484093 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G028082P08LogUp - q11EdgeS000G028082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734991490976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22968484093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (734991490976 : Int) = (1 : Int) * 1099511627776 * (22968484093 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082P08LogUp - q11EdgeS000G028082P08LogDown) / q11EdgeS000G028082P08LogDown) = N3.frac (1) (734991490976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34694881932257927831854863181096802250776805787150851368241974052709789305920887034031107883163810281899078163902024322630402289644053987328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-227233153526319723326889159119278958850777797032058735195787889122702551787179479047456770227593789531535207718022558200 : Int) * 34694881932257927831854863181096802250776805787150851368241974052709789305920887034031107883163810281899078163902024322630402289644053987328 - (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875 : Int) * 564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899) * (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 : Int) = (-1075982304165959492832516494685222916866782643318150193212792619000452404308463433910874223570361265633969726691523203341094774147785328205175 : Int) * 564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 * 34694881932257927831854863181096802250776805787150851368241974052709789305920887034031107883163810281899078163902024322630402289644053987328 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))))) = N3.frac (-1075982304165959492832516494685222916866782643318150193212792619000452404308463433910874223570361265633969726691523203341094774147785328205175) (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1075982304165959492832516494685222916866782643318150193212792619000452404308463433910874223570361265633969726691523203341094774147785328205175 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256) * (1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 : Int) = (369913332155612852805338806241509712144081052081707171925341191772051030666598123355849203355187806747165352704716923061297657878501256190567716590015638301 : Int) * 2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))))) + ((q11EdgeS000G028082P08LogK : Rat) * L2.lo)) = N3.frac (369913332155612852805338806241509712144081052081707171925341191772051030666598123355849203355187806747165352704716923061297657878501256190567716590015638301) (1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34694881932257927831854863181096802250776805787150851368241974052709789305920887034031107883163810281899078163902024322630402289644053987328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-227233153526319723326889159119278958850777797032058735195787889122702551787179479047456770227593789531535207718022558200 : Int) * 34694881932257927831854863181096802250776805787150851368241974052709789305920887034031107883163810281899078163902024322630402289644053987328 + (54378860336428421891566750515728958021191206481233683411253901466111714875107849235080108015122521721259882859008014202117919921875 : Int) * 564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899) * (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 : Int) = (-1075982295791615001022539523383943337444523108054704395102805373667351578527259343144265441368024631305101381617501243053860587021625660236425 : Int) * 564186522704993571136903372067578304773494094047040158708741398337789605016595865161268830504117098828111571640191609899 * 34694881932257927831854863181096802250776805787150851368241974052709789305920887034031107883163810281899078163902024322630402289644053987328 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))))) = N3.frac (-1075982295791615001022539523383943337444523108054704395102805373667351578527259343144265441368024631305101381617501243053860587021625660236425) (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734991490976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1075982295791615001022539523383943337444523108054704395102805373667351578527259343144265441368024631305101381617501243053860587021625660236425 : Int) * 734991490976 + (1 : Int) * 2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256) * (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 : Int) = (-1075982295787980257026746660118058463161909554973322478370433595016472537684486170472552886200849918215782356418269534365409910956090967941769 : Int) * 2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 * 734991490976 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))))) + ((q11EdgeS000G028082P08LogUp - q11EdgeS000G028082P08LogDown) / q11EdgeS000G028082P08LogDown)) = N3.frac (-1075982295787980257026746660118058463161909554973322478370433595016472537684486170472552886200849918215782356418269534365409910956090967941769) (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1075982295787980257026746660118058463161909554973322478370433595016472537684486170472552886200849918215782356418269534365409910956090967941769 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256) * (1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 : Int) = (369913336150544663093024839717360920901446237251772178475018486517301008817600957409069948034670865543002643268422978877657698643460027007489208678477796579 : Int) * 2671505908783860443052824464944453773309814045610615555354632002058653776555908301620395307003613391706229018620455872842540976302592157024256 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))))) + ((q11EdgeS000G028082P08LogUp - q11EdgeS000G028082P08LogDown) / q11EdgeS000G028082P08LogDown)) + ((q11EdgeS000G028082P08LogK : Rat) * L2.hi)) = N3.frac (369913336150544663093024839717360920901446237251772178475018486517301008817600957409069948034670865543002643268422978877657698643460027007489208678477796579) (1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319281371664 : Int) * 1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 ≤ (369913332155612852805338806241509712144081052081707171925341191772051030666598123355849203355187806747165352704716923061297657878501256190567716590015638301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463109128237514004457372305938830276055364438946182198307203918426128443078329435564039775224627890179175992812195593093483320077172333443534497628161048576 rfl
  have hInt115 : (369913332155612852805338806241509712144081052081707171925341191772051030666598123355849203355187806747165352704716923061297657878501256190567716590015638301 : Int) * 1099511627776 < ((319281371664 : Int)+1) * 1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810764157429838883198279008293258658513905716774822075753346772252779798458720955452155191570155411987871993514239435384443399732642194556465502371838951423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))))) + ((q11EdgeS000G028082P08LogK : Rat) * L2.lo))) = N3.frac (319281371664) 1099511627776 := root129_rdn_cert (319281371664 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319281375113 : Int)-1) * 1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 < (369913336150544663093024839717360920901446237251772178475018486517301008817600957409069948034670865543002643268422978877657698643460027007489208678477796579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 621997730740850883225630561683964856421698252095228990386357178388072419974526009713103633638375818739649197098958353963687738278154840827267934450094178303 rfl
  have hInt119 : (369913336150544663093024839717360920901446237251772178475018486517301008817600957409069948034670865543002643268422978877657698643460027007489208678477796579 : Int) * 1099511627776 ≤ (319281375113 : Int) * 1273873285667352887655651314232088934569270155721004274060550690678908241537050391016194966794783302167047986326435028477926719809814528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 651875554926502004430020752548124078147571903625775283674193512290835821562524381303091333156407483427398789227476674514238981531659687172732065549905821696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))))) + ((q11EdgeS000G028082P08LogUp - q11EdgeS000G028082P08LogDown) / q11EdgeS000G028082P08LogDown)) + ((q11EdgeS000G028082P08LogK : Rat) * L2.hi))) = N3.frac (319281375113) 1099511627776 := root129_rup_cert (319281375113 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082P08LogPositive.lo = N3.frac (19955085729) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G028082P08LogPositive.hi = N3.frac (319281375113) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319281371664 : Int) * 68719476736 = (19955085729 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))))) + ((q11EdgeS000G028082P08LogK : Rat) * L2.lo))) = q11EdgeS000G028082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319281375113 : Int) * 1099511627776 = (319281375113 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082P08LogY * q11EdgeS000G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P08LogY) * q11EdgeS000G028082P08LogP6) / ((1 : Rat) - (q11EdgeS000G028082P08LogY ^ 2))))) + ((q11EdgeS000G028082P08LogUp - q11EdgeS000G028082P08LogDown) / q11EdgeS000G028082P08LogDown)) + ((q11EdgeS000G028082P08LogK : Rat) * L2.hi))) = q11EdgeS000G028082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082P08LogValue : QI := ⟨((19955085729 : Rat) / 68719476736), ((319281375113 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P08LogValue_exact : logI q11EdgeS000G028082P08LogArgument = q11EdgeS000G028082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082P08LogArgument q11EdgeS000G028082P08LogK q11EdgeS000G028082P08LogPositive q11EdgeS000G028082P08LogValue q11EdgeS000G028082P08LogK_exact q11EdgeS000G028082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P08LogArgument = N3.frac (33455502420397013980362505765687490572233761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (33455502420397013980362505765687490572233761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33455502420397013980362505765687490572233760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P08LogPositive.lo = N3.frac (19955085729) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G028082P08LogPositive.hi = N3.frac (319281375113) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082P08LogValue.lo = N3.frac (19955085729) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G028082P08LogValue.hi = N3.frac (319281375113) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19955085729 : Int) * 68719476736 = (19955085729 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G028082P08LogPositive.lo = q11EdgeS000G028082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319281375113 : Int) * 1099511627776 = (319281375113 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082P08LogPositive.hi = q11EdgeS000G028082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082P08AtanMagnitude : Rat := ((5778653675708224414319 : Rat) / 250328018050000000000)
def q11EdgeS000G028082P08AtanReduced : Rat := ((250328018050000000000 : Rat) / 5778653675708224414319)
def q11EdgeS000G028082P08AtanRatio : Rat := ((250328018050000000000 : Rat) / 5778653675708224414319)
def q11EdgeS000G028082P08AtanDown : Rat := ((23815111793 : Rat) / 549755813888)
def q11EdgeS000G028082P08AtanUp : Rat := ((47630223587 : Rat) / 1099511627776)
def q11EdgeS000G028082P08AtanIndex : Nat := 0
theorem q11EdgeS000G028082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082P08AtanArgument = q11EdgeS000G028082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082P08AtanArgument = N3.frac (5778653675708224414319) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (5778653675708224414319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5778653675708224414319 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082P08AtanMagnitude = N3.frac (5778653675708224414319) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5778653675708224414319 : Int) * 250328018050000000000 = (5778653675708224414319 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082P08AtanArgument = q11EdgeS000G028082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082P08AtanMagnitude = q11EdgeS000G028082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G028082P08AtanMagnitude = N3.frac (5778653675708224414319) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (5778653675708224414319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5528325657658224414318 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (5778653675708224414319 : Int) = (250328018050000000000 : Int) * 1 * (5778653675708224414319 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082P08AtanMagnitude) = N3.frac (250328018050000000000) (5778653675708224414319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082P08AtanReduced = N3.frac (250328018050000000000) (5778653675708224414319) := rfl
  have hInt14 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 5778653675708224414319 = (250328018050000000000 : Int) * 5778653675708224414319 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082P08AtanMagnitude) = q11EdgeS000G028082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082P08AtanIndex_exact : atIdx q11EdgeS000G028082P08AtanReduced = q11EdgeS000G028082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G028082P08AtanReduced = N3.frac (250328018050000000000) (5778653675708224414319) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5778653675708224414319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5778653675708224414318 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 5778653675708224414319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3776029531308224414318 rfl
  have hBridge13 : q11EdgeS000G028082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082P08AtanIndex]
theorem q11EdgeS000G028082P08AtanRatio_exact : (q11EdgeS000G028082P08AtanReduced - (q11EdgeS000G028082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082P08AtanReduced * ((q11EdgeS000G028082P08AtanIndex : Rat) / 4)) = q11EdgeS000G028082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G028082P08AtanReduced = N3.frac (250328018050000000000) (5778653675708224414319) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 5778653675708224414319) * (5778653675708224414319 : Int) = (250328018050000000000 : Int) * 5778653675708224414319 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082P08AtanReduced - ((q11EdgeS000G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (5778653675708224414319) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5778653675708224414319 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082P08AtanReduced * ((q11EdgeS000G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082P08AtanReduced * ((q11EdgeS000G028082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (5778653675708224414319 : Int) = (250328018050000000000 : Int) * 5778653675708224414319 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P08AtanReduced - ((q11EdgeS000G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P08AtanReduced * ((q11EdgeS000G028082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (5778653675708224414319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082P08AtanRatio = N3.frac (250328018050000000000) (5778653675708224414319) := rfl
  have hInt35 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5778653675708224414319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 5778653675708224414319 = (250328018050000000000 : Int) * 5778653675708224414319 := rfl
  have hBridge38 : ((q11EdgeS000G028082P08AtanReduced - ((q11EdgeS000G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P08AtanReduced * ((q11EdgeS000G028082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082P08AtanDown_exact : rdn q11EdgeS000G028082P08AtanRatio = q11EdgeS000G028082P08AtanDown := by
  have hBridge1 : q11EdgeS000G028082P08AtanRatio = N3.frac (250328018050000000000) (5778653675708224414319) := rfl
  have hInt2 : 0 < (5778653675708224414319 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47630223586 : Int) * 5778653675708224414319 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4051943603722130072066 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((47630223586 : Int)+1) * 5778653675708224414319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1726710071986094342252 rfl
  have hBridge5 : (rdn q11EdgeS000G028082P08AtanRatio) = N3.frac (47630223586) 1099511627776 := root129_rdn_cert (47630223586 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47630223586 : Int) * 549755813888 = (23815111793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082P08AtanRatio) = q11EdgeS000G028082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082P08AtanUp_exact : rup q11EdgeS000G028082P08AtanRatio = q11EdgeS000G028082P08AtanUp := by
  have hBridge1 : q11EdgeS000G028082P08AtanRatio = N3.frac (250328018050000000000) (5778653675708224414319) := rfl
  have hInt2 : 0 < (5778653675708224414319 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47630223587 : Int)-1) * 5778653675708224414319 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4051943603722130072065 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (47630223587 : Int) * 5778653675708224414319 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1726710071986094342253 rfl
  have hBridge5 : (rup q11EdgeS000G028082P08AtanRatio) = N3.frac (47630223587) 1099511627776 := root129_rup_cert (47630223587 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P08AtanUp = N3.frac (47630223587) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47630223587 : Int) * 1099511627776 = (47630223587 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082P08AtanRatio) = q11EdgeS000G028082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082P08AtanH0 : Rat := ((793848121710775950479425850317239055556389394323703024419836296831434676357321596404207716176472078466925142739733659407 : Rat) / (315 * 2 ^ 390))
def q11EdgeS000G028082P08AtanH1 : Rat := ((875103326370557227214016037539488683995901626244850542218447052628228317227696111221947763329297 : Rat) / (315 * 2 ^ 312))
def q11EdgeS000G028082P08AtanH2 : Rat := ((1736912182606975905125726771856227328299241358161886572347766828655209167 : Rat) / (315 * 2 ^ 234))
def q11EdgeS000G028082P08AtanH3 : Rat := ((820896619099086349265660336397671223561118297565 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G028082P08AtanH4 : Rat := ((301767415272073858306213 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G028082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P08AtanP1 : Rat := ((567159549713087674849 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G028082P08AtanP2 : Rat := ((321669954830752369638128998223553147172801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G028082P08AtanP3 : Rat := ((182438186738038765453686598422842595006011605451377963104582049 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G028082P08AtanP4 : Rat := ((103471559840818269743925402668639360546096011038523661891366079577660023739354185601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G028082P08AtanP5 : Rat := ((58684883287429295678813341400443948202058308553645893099910348510947036853643703709239672576093085649249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G028082P08AtanP6 : Rat := ((33283691980263503678801319369949546792781755590747800318688523294214626254823413935373101222675017513798723498909778973038401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G028082P08AtanH6_exact : hsum (-q11EdgeS000G028082P08AtanDown ^ 2) 6 0 = q11EdgeS000G028082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge8 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (-567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082P08AtanH5_exact : hsum (-q11EdgeS000G028082P08AtanDown ^ 2) 5 1 = q11EdgeS000G028082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge8 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (-567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-567159549713087674849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH6)) = q11EdgeS000G028082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P08AtanDown ^ 2) 5 0 q11EdgeS000G028082P08AtanH6 q11EdgeS000G028082P08AtanH5 q11EdgeS000G028082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c2a578c7dceb230d : q11EdgeS000G028082P08AtanH4 = N3.frac (301767415272073858306213) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanH4_exact : hsum (-q11EdgeS000G028082P08AtanDown ^ 2) 4 2 = q11EdgeS000G028082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge8 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (-567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P08AtanH4 = N3.frac (301767415272073858306213) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c2a578c7dceb230d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-567159549713087674849 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-51559959064826152259 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH5) = N3.frac (-51559959064826152259) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-51559959064826152259 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301767415272073858306213 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH5)) = N3.frac (301767415272073858306213) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301767415272073858306213 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301767415272073858306213 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH5)) = q11EdgeS000G028082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P08AtanDown ^ 2) 4 1 q11EdgeS000G028082P08AtanH5 q11EdgeS000G028082P08AtanH4 q11EdgeS000G028082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6ca504cc911d676e : q11EdgeS000G028082P08AtanH3 = N3.frac (820896619099086349265660336397671223561118297565) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanH3_exact : hsum (-q11EdgeS000G028082P08AtanDown ^ 2) 3 3 = q11EdgeS000G028082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge8 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (-567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P08AtanH3 = N3.frac (820896619099086349265660336397671223561118297565) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ca504cc911d676e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P08AtanH4 = N3.frac (301767415272073858306213) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c2a578c7dceb230d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-567159549713087674849 : Int) * (301767415272073858306213 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-171150271363791746273197429319710713620536837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH4) = N3.frac (-171150271363791746273197429319710713620536837) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-171150271363791746273197429319710713620536837 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (820896619099086349265660336397671223561118297565 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH4)) = N3.frac (820896619099086349265660336397671223561118297565) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (820896619099086349265660336397671223561118297565 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (820896619099086349265660336397671223561118297565 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH4)) = q11EdgeS000G028082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P08AtanDown ^ 2) 3 2 q11EdgeS000G028082P08AtanH4 q11EdgeS000G028082P08AtanH3 q11EdgeS000G028082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af36bc90188eb197 : q11EdgeS000G028082P08AtanH2 = N3.frac (1736912182606975905125726771856227328299241358161886572347766828655209167) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanH2_exact : hsum (-q11EdgeS000G028082P08AtanDown ^ 2) 2 4 = q11EdgeS000G028082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge8 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (-567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P08AtanH2 = N3.frac (1736912182606975905125726771856227328299241358161886572347766828655209167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af36bc90188eb197
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P08AtanH3 = N3.frac (820896619099086349265660336397671223561118297565) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ca504cc911d676e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-567159549713087674849 : Int) * (820896619099086349265660336397671223561118297565 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-465579356849233861566341087516617143687620565010167910637855148442685 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH3) = N3.frac (-465579356849233861566341087516617143687620565010167910637855148442685) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-465579356849233861566341087516617143687620565010167910637855148442685 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1736912182606975905125726771856227328299241358161886572347766828655209167 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH3)) = N3.frac (1736912182606975905125726771856227328299241358161886572347766828655209167) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1736912182606975905125726771856227328299241358161886572347766828655209167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1736912182606975905125726771856227328299241358161886572347766828655209167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH3)) = q11EdgeS000G028082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P08AtanDown ^ 2) 2 3 q11EdgeS000G028082P08AtanH3 q11EdgeS000G028082P08AtanH2 q11EdgeS000G028082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_380c95ad9d8d8c03 : q11EdgeS000G028082P08AtanH1 = N3.frac (875103326370557227214016037539488683995901626244850542218447052628228317227696111221947763329297) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanH1_exact : hsum (-q11EdgeS000G028082P08AtanDown ^ 2) 1 5 = q11EdgeS000G028082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge8 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (-567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P08AtanH1 = N3.frac (875103326370557227214016037539488683995901626244850542218447052628228317227696111221947763329297) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_380c95ad9d8d8c03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P08AtanH2 = N3.frac (1736912182606975905125726771856227328299241358161886572347766828655209167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af36bc90188eb197
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-567159549713087674849 : Int) * (1736912182606975905125726771856227328299241358161886572347766828655209167 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-985106331378548768317084131616675509113900502995320455144231830103992174519739373407780140783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH2) = N3.frac (-985106331378548768317084131616675509113900502995320455144231830103992174519739373407780140783) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-985106331378548768317084131616675509113900502995320455144231830103992174519739373407780140783 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875103326370557227214016037539488683995901626244850542218447052628228317227696111221947763329297 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH2)) = N3.frac (875103326370557227214016037539488683995901626244850542218447052628228317227696111221947763329297) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875103326370557227214016037539488683995901626244850542218447052628228317227696111221947763329297 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875103326370557227214016037539488683995901626244850542218447052628228317227696111221947763329297 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH2)) = q11EdgeS000G028082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P08AtanDown ^ 2) 1 4 q11EdgeS000G028082P08AtanH2 q11EdgeS000G028082P08AtanH1 q11EdgeS000G028082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ec3d02a836b05f72 : q11EdgeS000G028082P08AtanH0 = N3.frac (793848121710775950479425850317239055556389394323703024419836296831434676357321596404207716176472078466925142739733659407) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanH0_exact : hsum (-q11EdgeS000G028082P08AtanDown ^ 2) 0 6 = q11EdgeS000G028082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge8 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (-567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P08AtanH0 = N3.frac (793848121710775950479425850317239055556389394323703024419836296831434676357321596404207716176472078466925142739733659407) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec3d02a836b05f72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P08AtanH1 = N3.frac (875103326370557227214016037539488683995901626244850542218447052628228317227696111221947763329297) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_380c95ad9d8d8c03
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-567159549713087674849 : Int) * (875103326370557227214016037539488683995901626244850542218447052628228317227696111221947763329297 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-496323208536750440119598101656198754018149368880380406001298198159074556062169521903891522007820851736477544851751153 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH1) = N3.frac (-496323208536750440119598101656198754018149368880380406001298198159074556062169521903891522007820851736477544851751153) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-496323208536750440119598101656198754018149368880380406001298198159074556062169521903891522007820851736477544851751153 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793848121710775950479425850317239055556389394323703024419836296831434676357321596404207716176472078466925142739733659407 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH1)) = N3.frac (793848121710775950479425850317239055556389394323703024419836296831434676357321596404207716176472078466925142739733659407) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793848121710775950479425850317239055556389394323703024419836296831434676357321596404207716176472078466925142739733659407 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793848121710775950479425850317239055556389394323703024419836296831434676357321596404207716176472078466925142739733659407 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P08AtanDown ^ 2)) * q11EdgeS000G028082P08AtanH1)) = q11EdgeS000G028082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P08AtanDown ^ 2) 0 5 q11EdgeS000G028082P08AtanH1 q11EdgeS000G028082P08AtanH0 q11EdgeS000G028082P08AtanH1_exact hBridge33
theorem q11EdgeS000G028082P08AtanP0_exact : (q11EdgeS000G028082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7048cff22ebd2d0f : q11EdgeS000G028082P08AtanP1 = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanP1_exact : (q11EdgeS000G028082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G028082P08AtanP1 = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7048cff22ebd2d0f
  have hBridge2 : q11EdgeS000G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge10 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (567159549713087674849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P08AtanP0 * (q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (567159549713087674849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (567159549713087674849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P08AtanP0 * (q11EdgeS000G028082P08AtanDown ^ 2)) = q11EdgeS000G028082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08AtanDown ^ 2) 0 q11EdgeS000G028082P08AtanP0 q11EdgeS000G028082P08AtanP1 q11EdgeS000G028082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4bd3beea8db5631b : q11EdgeS000G028082P08AtanP2 = N3.frac (321669954830752369638128998223553147172801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanP2_exact : (q11EdgeS000G028082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G028082P08AtanP2 = N3.frac (321669954830752369638128998223553147172801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4bd3beea8db5631b
  have hBridge2 : q11EdgeS000G028082P08AtanP1 = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7048cff22ebd2d0f
  have hBridge3 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge10 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (567159549713087674849 : Int) * (567159549713087674849 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (321669954830752369638128998223553147172801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P08AtanP1 * (q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (321669954830752369638128998223553147172801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321669954830752369638128998223553147172801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (321669954830752369638128998223553147172801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P08AtanP1 * (q11EdgeS000G028082P08AtanDown ^ 2)) = q11EdgeS000G028082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08AtanDown ^ 2) 1 q11EdgeS000G028082P08AtanP1 q11EdgeS000G028082P08AtanP2 q11EdgeS000G028082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba666b08eead7f12 : q11EdgeS000G028082P08AtanP3 = N3.frac (182438186738038765453686598422842595006011605451377963104582049) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanP3_exact : (q11EdgeS000G028082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G028082P08AtanP3 = N3.frac (182438186738038765453686598422842595006011605451377963104582049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba666b08eead7f12
  have hBridge2 : q11EdgeS000G028082P08AtanP2 = N3.frac (321669954830752369638128998223553147172801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4bd3beea8db5631b
  have hBridge3 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge10 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (321669954830752369638128998223553147172801 : Int) * (567159549713087674849 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (182438186738038765453686598422842595006011605451377963104582049 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P08AtanP2 * (q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (182438186738038765453686598422842595006011605451377963104582049) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182438186738038765453686598422842595006011605451377963104582049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (182438186738038765453686598422842595006011605451377963104582049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P08AtanP2 * (q11EdgeS000G028082P08AtanDown ^ 2)) = q11EdgeS000G028082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08AtanDown ^ 2) 2 q11EdgeS000G028082P08AtanP2 q11EdgeS000G028082P08AtanP3 q11EdgeS000G028082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68b5345f9a34c44a : q11EdgeS000G028082P08AtanP4 = N3.frac (103471559840818269743925402668639360546096011038523661891366079577660023739354185601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanP4_exact : (q11EdgeS000G028082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G028082P08AtanP4 = N3.frac (103471559840818269743925402668639360546096011038523661891366079577660023739354185601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_68b5345f9a34c44a
  have hBridge2 : q11EdgeS000G028082P08AtanP3 = N3.frac (182438186738038765453686598422842595006011605451377963104582049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba666b08eead7f12
  have hBridge3 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge10 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182438186738038765453686598422842595006011605451377963104582049 : Int) * (567159549713087674849 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (103471559840818269743925402668639360546096011038523661891366079577660023739354185601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P08AtanP3 * (q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (103471559840818269743925402668639360546096011038523661891366079577660023739354185601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103471559840818269743925402668639360546096011038523661891366079577660023739354185601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (103471559840818269743925402668639360546096011038523661891366079577660023739354185601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P08AtanP3 * (q11EdgeS000G028082P08AtanDown ^ 2)) = q11EdgeS000G028082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08AtanDown ^ 2) 3 q11EdgeS000G028082P08AtanP3 q11EdgeS000G028082P08AtanP4 q11EdgeS000G028082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa08fe5994cd5c85 : q11EdgeS000G028082P08AtanP5 = N3.frac (58684883287429295678813341400443948202058308553645893099910348510947036853643703709239672576093085649249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanP5_exact : (q11EdgeS000G028082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G028082P08AtanP5 = N3.frac (58684883287429295678813341400443948202058308553645893099910348510947036853643703709239672576093085649249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fa08fe5994cd5c85
  have hBridge2 : q11EdgeS000G028082P08AtanP4 = N3.frac (103471559840818269743925402668639360546096011038523661891366079577660023739354185601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_68b5345f9a34c44a
  have hBridge3 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge10 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103471559840818269743925402668639360546096011038523661891366079577660023739354185601 : Int) * (567159549713087674849 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (58684883287429295678813341400443948202058308553645893099910348510947036853643703709239672576093085649249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P08AtanP4 * (q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (58684883287429295678813341400443948202058308553645893099910348510947036853643703709239672576093085649249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58684883287429295678813341400443948202058308553645893099910348510947036853643703709239672576093085649249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (58684883287429295678813341400443948202058308553645893099910348510947036853643703709239672576093085649249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P08AtanP4 * (q11EdgeS000G028082P08AtanDown ^ 2)) = q11EdgeS000G028082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08AtanDown ^ 2) 4 q11EdgeS000G028082P08AtanP4 q11EdgeS000G028082P08AtanP5 q11EdgeS000G028082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44fb0cfe19288cde : q11EdgeS000G028082P08AtanP6 = N3.frac (33283691980263503678801319369949546792781755590747800318688523294214626254823413935373101222675017513798723498909778973038401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanP6_exact : (q11EdgeS000G028082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G028082P08AtanP6 = N3.frac (33283691980263503678801319369949546792781755590747800318688523294214626254823413935373101222675017513798723498909778973038401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44fb0cfe19288cde
  have hBridge2 : q11EdgeS000G028082P08AtanP5 = N3.frac (58684883287429295678813341400443948202058308553645893099910348510947036853643703709239672576093085649249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fa08fe5994cd5c85
  have hBridge3 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23815111793 : Int) * (23815111793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (567159549713087674849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P08AtanDown ^ 2) = (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanDown) := pow_two q11EdgeS000G028082P08AtanDown
  have hBridge10 : (q11EdgeS000G028082P08AtanDown ^ 2) = N3.frac (567159549713087674849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58684883287429295678813341400443948202058308553645893099910348510947036853643703709239672576093085649249 : Int) * (567159549713087674849 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (33283691980263503678801319369949546792781755590747800318688523294214626254823413935373101222675017513798723498909778973038401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P08AtanP5 * (q11EdgeS000G028082P08AtanDown ^ 2)) = N3.frac (33283691980263503678801319369949546792781755590747800318688523294214626254823413935373101222675017513798723498909778973038401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33283691980263503678801319369949546792781755590747800318688523294214626254823413935373101222675017513798723498909778973038401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (33283691980263503678801319369949546792781755590747800318688523294214626254823413935373101222675017513798723498909778973038401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P08AtanP5 * (q11EdgeS000G028082P08AtanDown ^ 2)) = q11EdgeS000G028082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P08AtanDown ^ 2) 5 q11EdgeS000G028082P08AtanP5 q11EdgeS000G028082P08AtanP6 q11EdgeS000G028082P08AtanP5_exact hBridge19
def q11EdgeS000G028082P08AtanSeries : QI := ⟨((74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Rat) / (4095 * 2 ^ 507)), ((74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G028082P08AtanShifted : QI := ⟨((74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Rat) / (4095 * 2 ^ 507)), ((74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G028082P08AtanPositive : QI := ⟨((49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361 : Rat) / (78105926513671875 * 2 ^ 507)), ((49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS000G028082P08AtanValue : QI := ⟨((839754181481 : Rat) / 549755813888), ((419877090741 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ce1f8abf660d126c : q11EdgeS000G028082P08AtanSeries.lo = N3.frac (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbd7f0aea1237156 : q11EdgeS000G028082P08AtanSeries.hi = N3.frac (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanSeries_exact : atser q11EdgeS000G028082P08AtanRatio = q11EdgeS000G028082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082P08AtanRatio q11EdgeS000G028082P08AtanDown q11EdgeS000G028082P08AtanUp q11EdgeS000G028082P08AtanH0 q11EdgeS000G028082P08AtanP6 q11EdgeS000G028082P08AtanSeries
    q11EdgeS000G028082P08AtanDown_exact q11EdgeS000G028082P08AtanUp_exact q11EdgeS000G028082P08AtanH0_exact q11EdgeS000G028082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P08AtanDown = N3.frac (23815111793) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G028082P08AtanUp = N3.frac (47630223587) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P08AtanH0 = N3.frac (793848121710775950479425850317239055556389394323703024419836296831434676357321596404207716176472078466925142739733659407) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec3d02a836b05f72
  have hBridge7 : q11EdgeS000G028082P08AtanP6 = N3.frac (33283691980263503678801319369949546792781755590747800318688523294214626254823413935373101222675017513798723498909778973038401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44fb0cfe19288cde
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (23815111793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23815111793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (23815111793 : Int) * (793848121710775950479425850317239055556389394323703024419836296831434676357321596404207716176472078466925142739733659407 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (18905581765205199673443358571759132623181151241258547156290610375799748494026387832419433576335897065032890327309239401822691086751 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanH0) = N3.frac (18905581765205199673443358571759132623181151241258547156290610375799748494026387832419433576335897065032890327309239401822691086751) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23815111793 : Int) * (33283691980263503678801319369949546792781755590747800318688523294214626254823413935373101222675017513798723498909778973038401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (792654845393752889708520185031244781639782114844461621058408209397805954394332508344824482783110528599349520227232499863830252696962993 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanP6) = N3.frac (792654845393752889708520185031244781639782114844461621058408209397805954394332508344824482783110528599349520227232499863830252696962993) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (792654845393752889708520185031244781639782114844461621058408209397805954394332508344824482783110528599349520227232499863830252696962993 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (792654845393752889708520185031244781639782114844461621058408209397805954394332508344824482783110528599349520227232499863830252696962993 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanP6) / (13 : Rat)) = N3.frac (792654845393752889708520185031244781639782114844461621058408209397805954394332508344824482783110528599349520227232499863830252696962993) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((18905581765205199673443358571759132623181151241258547156290610375799748494026387832419433576335897065032890327309239401822691086751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (792654845393752889708520185031244781639782114844461621058408209397805954394332508344824482783110528599349520227232499863830252696962993 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanH0) - ((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanP6) / (13 : Rat))) = N3.frac (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((18905581765205199673443358571759132623181151241258547156290610375799748494026387832419433576335897065032890327309239401822691086751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (792654845393752889708520185031244781639782114844461621058408209397805954394332508344824482783110528599349520227232499863830252696962993 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (74280199275074272716570078190686646181966692076588312086501806124057952306428403400400419830049505945747536405244688875806526246427717333348307666835633867 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanH0) + ((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanP6) / (13 : Rat))) = N3.frac (74280199275074272716570078190686646181966692076588312086501806124057952306428403400400419830049505945747536405244688875806526246427717333348307666835633867) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47630223587 : Int) * 549755813888 - (23815111793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G028082P08AtanUp - q11EdgeS000G028082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((74280199275074272716570078190686646181966692076588312086501806124057952306428403400400419830049505945747536405244688875806526246427717333348307666835633867 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanH0) + ((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P08AtanUp - q11EdgeS000G028082P08AtanDown)) = N3.frac (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082P08AtanSeries.lo = N3.frac (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce1f8abf660d126c
  have hBridge52 : q11EdgeS000G028082P08AtanSeries.hi = N3.frac (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbd7f0aea1237156
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanH0) - ((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanP6) / (13 : Rat))) = q11EdgeS000G028082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanH0) + ((q11EdgeS000G028082P08AtanDown * q11EdgeS000G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P08AtanUp - q11EdgeS000G028082P08AtanDown)) = q11EdgeS000G028082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ec3cdf1d361022a4 : q11EdgeS000G028082P08AtanShifted.lo = N3.frac (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3004146e9e57097 : q11EdgeS000G028082P08AtanShifted.hi = N3.frac (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanShifted_exact : atanS q11EdgeS000G028082P08AtanReduced = q11EdgeS000G028082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082P08AtanReduced q11EdgeS000G028082P08AtanRatio q11EdgeS000G028082P08AtanIndex q11EdgeS000G028082P08AtanSeries q11EdgeS000G028082P08AtanShifted
    q11EdgeS000G028082P08AtanIndex_exact q11EdgeS000G028082P08AtanRatio_exact q11EdgeS000G028082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P08AtanSeries.lo = N3.frac (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce1f8abf660d126c
  have hBridge5 : q11EdgeS000G028082P08AtanSeries.hi = N3.frac (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbd7f0aea1237156
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082P08AtanSeries.lo) = N3.frac (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082P08AtanSeries.hi) = N3.frac (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082P08AtanShifted.lo = N3.frac (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec3cdf1d361022a4
  have hBridge17 : q11EdgeS000G028082P08AtanShifted.hi = N3.frac (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3004146e9e57097
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082P08AtanSeries.lo) = q11EdgeS000G028082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082P08AtanSeries.hi) = q11EdgeS000G028082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f27a5311b7688294 : q11EdgeS000G028082P08AtanPositive.lo = N3.frac (49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a5dd3de1273d961 : q11EdgeS000G028082P08AtanPositive.hi = N3.frac (49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P08AtanPositive_exact : atanP q11EdgeS000G028082P08AtanMagnitude = q11EdgeS000G028082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082P08AtanMagnitude q11EdgeS000G028082P08AtanReduced q11EdgeS000G028082P08AtanShifted q11EdgeS000G028082P08AtanPositive
    q11EdgeS000G028082P08AtanReduced_exact q11EdgeS000G028082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P08AtanMagnitude = N3.frac (5778653675708224414319) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (5778653675708224414319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5528325657658224414318 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082P08AtanShifted.lo = N3.frac (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec3cdf1d361022a4
  have hBridge24 : q11EdgeS000G028082P08AtanShifted.hi = N3.frac (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3004146e9e57097
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (74280199276634765918906990811232012472982685243341303955912579666876341924307541250799216242939234155225685773152341620306301651793544904198733146368014027 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P08AtanShifted.hi) = N3.frac (49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (74280199275074272217197525592622325665598975506904099653439073772047131039631231479782668561620025688508112251885055858216328503271242419135248467748948277 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P08AtanShifted.lo) = N3.frac (49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082P08AtanPositive.lo = N3.frac (49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f27a5311b7688294
  have hBridge46 : q11EdgeS000G028082P08AtanPositive.hi = N3.frac (49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a5dd3de1273d961
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P08AtanShifted.hi) = q11EdgeS000G028082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P08AtanShifted.lo) = q11EdgeS000G028082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082P08AtanValue_exact : atanI q11EdgeS000G028082P08AtanArgument = q11EdgeS000G028082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082P08AtanArgument q11EdgeS000G028082P08AtanMagnitude q11EdgeS000G028082P08AtanPositive q11EdgeS000G028082P08AtanValue
    q11EdgeS000G028082P08AtanMagnitude_exact q11EdgeS000G028082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P08AtanArgument = N3.frac (5778653675708224414319) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (5778653675708224414319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5778653675708224414319 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P08AtanPositive.lo = N3.frac (49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f27a5311b7688294
  have hBridge10 : q11EdgeS000G028082P08AtanPositive.hi = N3.frac (49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a5dd3de1273d961
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1679508362962 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27234408912280468016348631350902228156504137400153858049948985812208185411993221941043310725045558440122824695900552674521545876512870806308903308084231431109205752283136 rfl
  have hInt13 : (49988963769369044989251956843886215708761847173788090880274899225764378974548747602948664291353267728971071752674061520354052591529721499659636694340409320842848166131361 : Int) * 1099511627776 < ((1679508362962 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5491505490392141743670928728465492859919566649031567518737728426936511600402145007801882214589640591939872988431377234616014342128244146213997864958968568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS000G028082P08AtanPositive.lo) = N3.frac (1679508362962) 1099511627776 := root129_rdn_cert (1679508362962 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1679508362964 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27234419564794559354409509756563779694293145562574971170946712394680510627001520772423294343375329923242836693798718178030352996867219122635885693520971564562749170122751 rfl
  have hInt17 : (49988963769398809044700267072687635833203266342143707948767843587815367650332937204627949247998023655869182100025803604421416654225869645700828582473926055693048121215327 : Int) * 1099511627776 ≤ (1679508362964 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5491494837878050405610050322803941322130558486610454397740001844464186385393846176421898596259869108819860990533211731107207221773895829887015479522228435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS000G028082P08AtanPositive.hi) = N3.frac (1679508362964) 1099511627776 := root129_rup_cert (1679508362964 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082P08AtanValue.lo = N3.frac (839754181481) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G028082P08AtanValue.hi = N3.frac (419877090741) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679508362962 : Int) * 549755813888 = (839754181481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082P08AtanPositive.lo) = q11EdgeS000G028082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679508362964 : Int) * 274877906944 = (419877090741 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082P08AtanPositive.hi) = q11EdgeS000G028082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082P08 : EV := ⟨⟨((-1001673356839 : Rat) / 1099511627776), ((-500836677423 : Rat) / 549755813888)⟩, ⟨((19955085729 : Rat) / 137438953472), ((319281375113 : Rat) / 2199023255552)⟩, ⟨((839754181481 : Rat) / 549755813888), ((419877090741 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G028082P08AtU_exact : edge q11EdgeS000G028082P08U q11EdgeS000G028082Y = q11EdgeS000G028082P08 := by
  refine q11Edge082_exact q11EdgeS000G028082P08U q11EdgeS000G028082Y q11EdgeS000G028082P08LogArgument q11EdgeS000G028082P08AtanArgument q11EdgeS000G028082P08LogValue q11EdgeS000G028082P08AtanValue q11EdgeS000G028082P08
    q11EdgeS000G028082P08LogArgument_exact q11EdgeS000G028082P08AtanArgument_exact q11EdgeS000G028082P08LogValue_exact q11EdgeS000G028082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P08U = N3.frac (5778653675708224414319) (5002389890224093405000) := rfl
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
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (5778653675708224414319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5778653675708224414319 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082P08LogValue.lo = N3.frac (19955085729) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G028082P08LogValue.hi = N3.frac (319281375113) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (19955085729 : Int) * (137438953472 : Int) = (19955085729 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.lo) = N3.frac (19955085729) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319281375113 : Int) * (2199023255552 : Int) = (319281375113 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.hi) = N3.frac (319281375113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082P08AtanValue.lo = N3.frac (839754181481) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G028082P08AtanValue.hi = N3.frac (419877090741) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((19955085729 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117483867743 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.lo) - (1 : Rat)) = N3.frac (-117483867743) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687523231371312361143177052160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5778653675708224414319 : Int) * (-117483867743 : Int) * (687523231371312361143177052160000 : Int) = (-678898584169505848949217031412017 : Int) * 5002389890224093405000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.lo) - (1 : Rat))) = N3.frac (-678898584169505848949217031412017) (687523231371312361143177052160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (839754181481 : Int) * (4297020196070702257144856576 : Int) = (328459374842716787081328125 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082P08AtanValue.lo) = N3.frac (328459374842716787081328125) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687523231371312361143177052160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687523231371312361143177052160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-678898584169505848949217031412017 : Int) * 4297020196070702257144856576 + (328459374842716787081328125 : Int) * 687523231371312361143177052160000) * (687523231371312361143177052160000 : Int) = (-626345084194671163016204531412017 : Int) * 687523231371312361143177052160000 * 4297020196070702257144856576 := rfl
  have hBridge57 : ((q11EdgeS000G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P08AtanValue.lo)) = N3.frac (-626345084194671163016204531412017) (687523231371312361143177052160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319281375113 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879741880439 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879741880439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5778653675708224414319 : Int) * (-1879741880439 : Int) * (11000371701940997778290832834560000 : Int) = (-10862377326781517055669806497606041 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10862377326781517055669806497606041) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (419877090741 : Int) * (2148510098035351128572428288 : Int) = (164229687421553962304765625 : Int) * 1000477978044818681 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082P08AtanValue.hi) = N3.frac (164229687421553962304765625) (2148510098035351128572428288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10862377326781517055669806497606041 : Int) * 2148510098035351128572428288 + (164229687421553962304765625 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-10021521327183160768669406497606041 : Int) * 11000371701940997778290832834560000 * 2148510098035351128572428288 := rfl
  have hBridge77 : ((q11EdgeS000G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P08AtanValue.hi)) = N3.frac (-10021521327183160768669406497606041) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687523231371312361143177052160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1001673356839 : Int) * 687523231371312361143177052160000 ≤ (-626345084194671163016204531412017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120265518107131140245660324855808 rfl
  have hInt80 : (-626345084194671163016204531412017 : Int) * 1099511627776 < ((-1001673356839 : Int)+1) * 687523231371312361143177052160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567257713264181220897516727304191 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P08AtanValue.lo))) = N3.frac (-1001673356839) 1099511627776 := root129_rdn_cert (-1001673356839 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1001673354846 : Int)-1) * 11000371701940997778290832834560000 < (-10021521327183160768669406497606041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4185412574749511264728538031325183 rfl
  have hInt84 : (-10021521327183160768669406497606041 : Int) * 1099511627776 ≤ (-1001673354846 : Int) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6814959127191486513562294803234816 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P08AtanValue.hi))) = N3.frac (-1001673354846) 1099511627776 := root129_rup_cert (-1001673354846 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082P08.g.lo = N3.frac (-1001673356839) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1001673356839 : Int) * 1099511627776 = (-1001673356839 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P08AtanValue.lo))) = q11EdgeS000G028082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082P08.g.hi = N3.frac (-500836677423) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1001673354846 : Int) * 549755813888 = (-500836677423 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P08AtanValue.hi))) = q11EdgeS000G028082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082P08.l.lo = N3.frac (19955085729) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19955085729 : Int) * 137438953472 = (19955085729 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.lo) = q11EdgeS000G028082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082P08.l.hi = N3.frac (319281375113) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319281375113 : Int) * 2199023255552 = (319281375113 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P08LogValue.hi) = q11EdgeS000G028082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082P08.a.lo = N3.frac (839754181481) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839754181481 : Int) * 549755813888 = (839754181481 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G028082P08AtanValue.lo = q11EdgeS000G028082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082P08.a.hi = N3.frac (419877090741) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419877090741 : Int) * 274877906944 = (419877090741 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G028082P08AtanValue.hi = q11EdgeS000G028082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082P08_exact : edge (q11EdgeS000G028082X - pinnedEdge 8) q11EdgeS000G028082Y = q11EdgeS000G028082P08 := by
  rw [q11EdgeS000G028082P08U_exact]
  exact q11EdgeS000G028082P08AtU_exact

end Li2Lean.P0.Q11Data
end
