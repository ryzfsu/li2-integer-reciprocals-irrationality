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
def q11EdgeS000G028082P06U : Rat := ((7029251148264247765569 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082P06LogArgument : Rat := ((49473035821995086848836983128032209181893761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082P06AtanArgument : Rat := ((7029251148264247765569 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082P06U_exact : q11EdgeS000G028082X - pinnedEdge 6 = q11EdgeS000G028082P06U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 32 - (32 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (7029251148264247765569 : Int) * 5002389890224093405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G028082X - pinnedEdge 6) = N3.frac (7029251148264247765569) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082P06U = N3.frac (7029251148264247765569) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7029251148264247765569 : Int) * 5002389890224093405000 = (7029251148264247765569 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X - pinnedEdge 6) = q11EdgeS000G028082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082P06LogArgument_exact : q11EdgeS000G028082P06U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082P06LogArgument := by
  have hBridge1 : q11EdgeS000G028082P06U = N3.frac (7029251148264247765569) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7029251148264247765569 : Int) * (7029251148264247765569 : Int) * (25023904613816217267225568754164494025000000 : Int) = (49410371705374245723034483128032209181893761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082P06U * q11EdgeS000G028082P06U) = N3.frac (49410371705374245723034483128032209181893761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06U ^ 2) = (q11EdgeS000G028082P06U * q11EdgeS000G028082P06U) := pow_two q11EdgeS000G028082P06U
  have hBridge8 : (q11EdgeS000G028082P06U ^ 2) = N3.frac (49410371705374245723034483128032209181893761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49410371705374245723034483128032209181893761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (49473035821995086848836983128032209181893761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082P06U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (49473035821995086848836983128032209181893761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082P06LogArgument = N3.frac (49473035821995086848836983128032209181893761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49473035821995086848836983128032209181893761 : Int) * 25023904613816217267225568754164494025000000 = (49473035821995086848836983128032209181893761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082P06U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082P06AtanArgument_exact : q11EdgeS000G028082P06U / q11EdgeS000G028082Y = q11EdgeS000G028082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G028082P06U = N3.frac (7029251148264247765569) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7029251148264247765569 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (7029251148264247765569 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082P06U / q11EdgeS000G028082Y) = N3.frac (7029251148264247765569) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082P06AtanArgument = N3.frac (7029251148264247765569) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7029251148264247765569 : Int) * 250328018050000000000 = (7029251148264247765569 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082P06U / q11EdgeS000G028082Y) = q11EdgeS000G028082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082P06LogK : Int := 1
def q11EdgeS000G028082P06LogDown : Rat := ((543442150487 : Rat) / 549755813888)
def q11EdgeS000G028082P06LogUp : Rat := ((1086884300975 : Rat) / 1099511627776)
def q11EdgeS000G028082P06LogY : Rat := ((-6313663401 : Rat) / 1093197964375)
theorem q11EdgeS000G028082P06LogK_exact : logRed q11EdgeS000G028082P06LogArgument = q11EdgeS000G028082P06LogK := by
  have hBridge1 : q11EdgeS000G028082P06LogArgument = N3.frac (49473035821995086848836983128032209181893761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7117312736577981882202242795080156332172159 : Int) * 49473035821995086848836983128032209181893761 + (14071148104467051856914578234791930605445692 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082P06LogArgument.num = (49473035821995086848836983128032209181893761 : Int) ∧ q11EdgeS000G028082P06LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (-7117312736577981882202242795080156332172159) (14071148104467051856914578234791930605445692) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49473035821995086848836983128032209181893761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49473035821995086848836983128032209181893761 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49473035821995086848836983128032209181893761 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50047809227632434534451137508328988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49473035821995086848836983128032209181893761 : Int) * 1 * (50047809227632434534451137508328988050000000 : Int) = (49473035821995086848836983128032209181893761 : Int) * 25023904613816217267225568754164494025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082P06LogArgument / pow2z (1 : Int)) = N3.frac (49473035821995086848836983128032209181893761) (50047809227632434534451137508328988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50047809227632434534451137508328988050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50047809227632434534451137508328988049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49473035821995086848836983128032209181893761 : Int) * 3 ≤ (4 : Int) * 50047809227632434534451137508328988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51772129444544477591293600649219324654318717 rfl
  have hBridge42 : (q11EdgeS000G028082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50047809227632434534451137508328988050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50047809227632434534451137508328988049999999 rfl
  have hInt45 : (2 : Int) * 50047809227632434534451137508328988050000000 ≤ (49473035821995086848836983128032209181893761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48323489010720391477608674367438651445681283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G028082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G028082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49473035821995086848836983128032209181893761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G028082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G028082P06LogDown_exact : rdn (q11EdgeS000G028082P06LogArgument / pow2z q11EdgeS000G028082P06LogK) = q11EdgeS000G028082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P06LogArgument = N3.frac (49473035821995086848836983128032209181893761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50047809227632434534451137508328988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49473035821995086848836983128032209181893761 : Int) * 1 * (50047809227632434534451137508328988050000000 : Int) = (49473035821995086848836983128032209181893761 : Int) * 25023904613816217267225568754164494025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P06LogArgument / pow2z q11EdgeS000G028082P06LogK) = N3.frac (49473035821995086848836983128032209181893761) (50047809227632434534451137508328988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50047809227632434534451137508328988050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086884300974 : Int) * 50047809227632434534451137508328988050000000 ≤ (49473035821995086848836983128032209181893761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6790671052500060072438253796293062708705536 rfl
  have hInt18 : (49473035821995086848836983128032209181893761 : Int) * 1099511627776 < ((1086884300974 : Int)+1) * 50047809227632434534451137508328988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43257138175132374462012883712035925341294463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082P06LogArgument / pow2z q11EdgeS000G028082P06LogK)) = N3.frac (1086884300974) 1099511627776 := root129_rdn_cert (1086884300974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P06LogDown = N3.frac (543442150487) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086884300974 : Int) * 549755813888 = (543442150487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082P06LogArgument / pow2z q11EdgeS000G028082P06LogK)) = q11EdgeS000G028082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P06LogUp_exact : rup (q11EdgeS000G028082P06LogArgument / pow2z q11EdgeS000G028082P06LogK) = q11EdgeS000G028082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P06LogArgument = N3.frac (49473035821995086848836983128032209181893761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50047809227632434534451137508328988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49473035821995086848836983128032209181893761 : Int) * 1 * (50047809227632434534451137508328988050000000 : Int) = (49473035821995086848836983128032209181893761 : Int) * 25023904613816217267225568754164494025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P06LogArgument / pow2z q11EdgeS000G028082P06LogK) = N3.frac (49473035821995086848836983128032209181893761) (50047809227632434534451137508328988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50047809227632434534451137508328988050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086884300975 : Int)-1) * 50047809227632434534451137508328988050000000 < (49473035821995086848836983128032209181893761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6790671052500060072438253796293062708705535 rfl
  have hInt18 : (49473035821995086848836983128032209181893761 : Int) * 1099511627776 ≤ (1086884300975 : Int) * 50047809227632434534451137508328988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43257138175132374462012883712035925341294464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082P06LogArgument / pow2z q11EdgeS000G028082P06LogK)) = N3.frac (1086884300975) 1099511627776 := root129_rup_cert (1086884300975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P06LogUp = N3.frac (1086884300975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086884300975 : Int) * 1099511627776 = (1086884300975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082P06LogArgument / pow2z q11EdgeS000G028082P06LogK)) = q11EdgeS000G028082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P06LogY_exact : logCoordinate q11EdgeS000G028082P06LogDown = q11EdgeS000G028082P06LogY := by
  have hBridge1 : q11EdgeS000G028082P06LogDown = N3.frac (543442150487) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((543442150487 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-6313663401 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082P06LogDown - (1 : Rat)) = N3.frac (-6313663401) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((543442150487 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1093197964375 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082P06LogDown + (1 : Rat)) = N3.frac (1093197964375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6313663401 : Int) * 549755813888 * (1093197964375 : Int) = (-6313663401 : Int) * 549755813888 * (1093197964375 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082P06LogDown - (1 : Rat)) / (q11EdgeS000G028082P06LogDown + (1 : Rat))) = N3.frac (-6313663401) (1093197964375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082P06LogDown = ((q11EdgeS000G028082P06LogDown - (1 : Rat)) / (q11EdgeS000G028082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082P06LogDown = N3.frac (-6313663401) (1093197964375) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt23 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6313663401 : Int) * 1093197964375 = (-6313663401 : Int) * 1093197964375 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082P06LogDown = q11EdgeS000G028082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082P06LogH0 : Rat := ((187708395403036665261671281063177727094983323978193077983674878709007859923742955097544217820177788773582035254375004791132 : Rat) / 187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125)
def q11EdgeS000G028082P06LogH1 : Rat := ((157068802094339844879294592721172360916506920156017980745564115570100344020740736449088888325106221 : Rat) / 471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375)
def q11EdgeS000G028082P06LogH2 : Rat := ((26285966744907718245865384629326806661640819787855806125862988997803678432 : Rat) / 131426702371289229256603627667548168591410165315956153093159198760986328125)
def q11EdgeS000G028082P06LogH3 : Rat := ((15710832901848610447554865321640656229493794845207 : Rat) / 109972977202480733461499967978928050670928955078125)
def q11EdgeS000G028082P06LogH4 : Rat := ((13146258443559951602528084 : Rat) / 118313097142050733144921875)
def q11EdgeS000G028082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P06LogP1 : Rat := ((39862345541126886801 : Rat) / 1195081789313643769140625)
def q11EdgeS000G028082P06LogP2 : Rat := ((1589006592040198593693124308942268013601 : Rat) / 1428220483149100434564934649076987671051025390625)
def q11EdgeS000G028082P06LogP3 : Rat := ((63341529839034840467289477381881943097651769785071455380401 : Rat) / 1706840290536223756579267891786339851836495653453976014196872711181640625)
def q11EdgeS000G028082P06LogP4 : Rat := ((2524941949547206124736624230904321735553043607982026721429324435671574320987201 : Rat) / 2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625)
def q11EdgeS000G028082P06LogP5 : Rat := ((100650108464137300842091611093836881149050783757719988556341417501113807099887750852644554096834001 : Rat) / 2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625)
def q11EdgeS000G028082P06LogP6 : Rat := ((4012149402349341062917843483928542342533844538971924868293007179600814101712266371721270433224641211838958251614920801 : Rat) / 2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625)
theorem q11EdgeS000G028082P06LogH6_exact : hsum (q11EdgeS000G028082P06LogY ^ 2) 6 0 = q11EdgeS000G028082P06LogH6 := by
  have hBridge1 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt2 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge6 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge8 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082P06LogH5_exact : hsum (q11EdgeS000G028082P06LogY ^ 2) 5 1 = q11EdgeS000G028082P06LogH5 := by
  have hBridge1 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt2 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge6 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge8 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39862345541126886801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1195081789313643769140625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH6)) = q11EdgeS000G028082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 5 0 q11EdgeS000G028082P06LogH6 q11EdgeS000G028082P06LogH5 q11EdgeS000G028082P06LogH6_exact hBridge32
theorem q11EdgeS000G028082P06LogH4_exact : hsum (q11EdgeS000G028082P06LogY ^ 2) 4 2 = q11EdgeS000G028082P06LogH4 := by
  have hBridge1 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt2 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge6 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge8 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P06LogH4 = N3.frac (13146258443559951602528084) (118313097142050733144921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13145899682450081460546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39862345541126886801 : Int) * (1 : Int) * (13145899682450081460546875 : Int) = (39862345541126886801 : Int) * 1195081789313643769140625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH5) = N3.frac (39862345541126886801) (13145899682450081460546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13145899682450081460546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118313097142050733144921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13145899682450081460546875 + (39862345541126886801 : Int) * 9) * (118313097142050733144921875 : Int) = (13146258443559951602528084 : Int) * 9 * 13145899682450081460546875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH5)) = N3.frac (13146258443559951602528084) (118313097142050733144921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118313097142050733144921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118313097142050733144921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13146258443559951602528084 : Int) * 118313097142050733144921875 = (13146258443559951602528084 : Int) * 118313097142050733144921875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH5)) = q11EdgeS000G028082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 4 1 q11EdgeS000G028082P06LogH5 q11EdgeS000G028082P06LogH4 q11EdgeS000G028082P06LogH5_exact hBridge32
theorem q11EdgeS000G028082P06LogH3_exact : hsum (q11EdgeS000G028082P06LogY ^ 2) 3 3 = q11EdgeS000G028082P06LogH3 := by
  have hBridge1 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt2 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge6 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge8 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P06LogH3 = N3.frac (15710832901848610447554865321640656229493794845207) (109972977202480733461499967978928050670928955078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P06LogH4 = N3.frac (13146258443559951602528084) (118313097142050733144921875) := rfl
  have hInt19 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118313097142050733144921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15710425314640104780214281139846864381561279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39862345541126886801 : Int) * (13146258443559951602528084 : Int) * (15710425314640104780214281139846864381561279296875 : Int) = (58226744072238191512025970541692561787935476 : Int) * 1195081789313643769140625 * 118313097142050733144921875 := rfl
  have hBridge23 : ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH4) = N3.frac (58226744072238191512025970541692561787935476) (15710425314640104780214281139846864381561279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15710425314640104780214281139846864381561279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109972977202480733461499967978928050670928955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15710425314640104780214281139846864381561279296875 + (58226744072238191512025970541692561787935476 : Int) * 7) * (109972977202480733461499967978928050670928955078125 : Int) = (15710832901848610447554865321640656229493794845207 : Int) * 7 * 15710425314640104780214281139846864381561279296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH4)) = N3.frac (15710832901848610447554865321640656229493794845207) (109972977202480733461499967978928050670928955078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109972977202480733461499967978928050670928955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109972977202480733461499967978928050670928955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15710832901848610447554865321640656229493794845207 : Int) * 109972977202480733461499967978928050670928955078125 = (15710832901848610447554865321640656229493794845207 : Int) * 109972977202480733461499967978928050670928955078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH4)) = q11EdgeS000G028082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 3 2 q11EdgeS000G028082P06LogH4 q11EdgeS000G028082P06LogH3 q11EdgeS000G028082P06LogH4_exact hBridge32
theorem q11EdgeS000G028082P06LogH2_exact : hsum (q11EdgeS000G028082P06LogY ^ 2) 2 4 = q11EdgeS000G028082P06LogH2 := by
  have hBridge1 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt2 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge6 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge8 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P06LogH2 = N3.frac (26285966744907718245865384629326806661640819787855806125862988997803678432) (131426702371289229256603627667548168591410165315956153093159198760986328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P06LogH3 = N3.frac (15710832901848610447554865321640656229493794845207) (109972977202480733461499967978928050670928955078125) := rfl
  have hInt19 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109972977202480733461499967978928050670928955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131426702371289229256603627667548168591410165315956153093159198760986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39862345541126886801 : Int) * (15710832901848610447554865321640656229493794845207 : Int) * (131426702371289229256603627667548168591410165315956153093159198760986328125 : Int) = (626270649872394544659095817172943358786724664575507231149245606412807 : Int) * 1195081789313643769140625 * 109972977202480733461499967978928050670928955078125 := rfl
  have hBridge23 : ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH3) = N3.frac (626270649872394544659095817172943358786724664575507231149245606412807) (131426702371289229256603627667548168591410165315956153093159198760986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131426702371289229256603627667548168591410165315956153093159198760986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131426702371289229256603627667548168591410165315956153093159198760986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131426702371289229256603627667548168591410165315956153093159198760986328125 + (626270649872394544659095817172943358786724664575507231149245606412807 : Int) * 5) * (131426702371289229256603627667548168591410165315956153093159198760986328125 : Int) = (26285966744907718245865384629326806661640819787855806125862988997803678432 : Int) * 5 * 131426702371289229256603627667548168591410165315956153093159198760986328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH3)) = N3.frac (26285966744907718245865384629326806661640819787855806125862988997803678432) (131426702371289229256603627667548168591410165315956153093159198760986328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131426702371289229256603627667548168591410165315956153093159198760986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131426702371289229256603627667548168591410165315956153093159198760986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26285966744907718245865384629326806661640819787855806125862988997803678432 : Int) * 131426702371289229256603627667548168591410165315956153093159198760986328125 = (26285966744907718245865384629326806661640819787855806125862988997803678432 : Int) * 131426702371289229256603627667548168591410165315956153093159198760986328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH3)) = q11EdgeS000G028082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 2 3 q11EdgeS000G028082P06LogH3 q11EdgeS000G028082P06LogH2 q11EdgeS000G028082P06LogH3_exact hBridge32
theorem q11EdgeS000G028082P06LogH1_exact : hsum (q11EdgeS000G028082P06LogY ^ 2) 1 5 = q11EdgeS000G028082P06LogH1 := by
  have hBridge1 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt2 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge6 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge8 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P06LogH1 = N3.frac (157068802094339844879294592721172360916506920156017980745564115570100344020740736449088888325106221) (471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P06LogH2 = N3.frac (26285966744907718245865384629326806661640819787855806125862988997803678432) (131426702371289229256603627667548168591410165315956153093159198760986328125) := rfl
  have hInt19 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131426702371289229256603627667548168591410165315956153093159198760986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157065658633472040633867274690932140348828442125384896166907197109521917665307410061359405517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39862345541126886801 : Int) * (26285966744907718245865384629326806661640819787855806125862988997803678432 : Int) * (157065658633472040633867274690932140348828442125384896166907197109521917665307410061359405517578125 : Int) = (1047820289268081809106010080073522559492676877694859552306153526142118477775462576494269176032 : Int) * 1195081789313643769140625 * 131426702371289229256603627667548168591410165315956153093159198760986328125 := rfl
  have hBridge23 : ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH2) = N3.frac (1047820289268081809106010080073522559492676877694859552306153526142118477775462576494269176032) (157065658633472040633867274690932140348828442125384896166907197109521917665307410061359405517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157065658633472040633867274690932140348828442125384896166907197109521917665307410061359405517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157065658633472040633867274690932140348828442125384896166907197109521917665307410061359405517578125 + (1047820289268081809106010080073522559492676877694859552306153526142118477775462576494269176032 : Int) * 3) * (471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375 : Int) = (157068802094339844879294592721172360916506920156017980745564115570100344020740736449088888325106221 : Int) * 3 * 157065658633472040633867274690932140348828442125384896166907197109521917665307410061359405517578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH2)) = N3.frac (157068802094339844879294592721172360916506920156017980745564115570100344020740736449088888325106221) (471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157068802094339844879294592721172360916506920156017980745564115570100344020740736449088888325106221 : Int) * 471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375 = (157068802094339844879294592721172360916506920156017980745564115570100344020740736449088888325106221 : Int) * 471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH2)) = q11EdgeS000G028082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 1 4 q11EdgeS000G028082P06LogH2 q11EdgeS000G028082P06LogH1 q11EdgeS000G028082P06LogH2_exact hBridge32
theorem q11EdgeS000G028082P06LogH0_exact : hsum (q11EdgeS000G028082P06LogY ^ 2) 0 6 = q11EdgeS000G028082P06LogH0 := by
  have hBridge1 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt2 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge6 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge8 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P06LogH0 = N3.frac (187708395403036665261671281063177727094983323978193077983674878709007859923742955097544217820177788773582035254375004791132) (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P06LogH1 = N3.frac (157068802094339844879294592721172360916506920156017980745564115570100344020740736449088888325106221) (471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375) := rfl
  have hInt19 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39862345541126886801 : Int) * (157068802094339844879294592721172360916506920156017980745564115570100344020740736449088888325106221 : Int) * (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 : Int) = (2087043620938483111565811124835935346493183249274399790093907040100227448987608277003395296912451305144976512455963007 : Int) * 1195081789313643769140625 * 471196975900416121901601824072796421046485326376154688500721591328565752995922230184078216552734375 := rfl
  have hBridge23 : ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH1) = N3.frac (2087043620938483111565811124835935346493183249274399790093907040100227448987608277003395296912451305144976512455963007) (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 + (2087043620938483111565811124835935346493183249274399790093907040100227448987608277003395296912451305144976512455963007 : Int) * 1) * (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 : Int) = (187708395403036665261671281063177727094983323978193077983674878709007859923742955097544217820177788773582035254375004791132 : Int) * 1 * 187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH1)) = N3.frac (187708395403036665261671281063177727094983323978193077983674878709007859923742955097544217820177788773582035254375004791132) (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187708395403036665261671281063177727094983323978193077983674878709007859923742955097544217820177788773582035254375004791132 : Int) * 187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 = (187708395403036665261671281063177727094983323978193077983674878709007859923742955097544217820177788773582035254375004791132 : Int) * 187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P06LogY ^ 2) * q11EdgeS000G028082P06LogH1)) = q11EdgeS000G028082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 0 5 q11EdgeS000G028082P06LogH1 q11EdgeS000G028082P06LogH0 q11EdgeS000G028082P06LogH1_exact hBridge32
theorem q11EdgeS000G028082P06LogP0_exact : (q11EdgeS000G028082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P06LogP0 := by
  have hBridge1 : q11EdgeS000G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082P06LogP1_exact : (q11EdgeS000G028082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P06LogP1 := by
  have hBridge1 : q11EdgeS000G028082P06LogP1 = N3.frac (39862345541126886801) (1195081789313643769140625) := rfl
  have hBridge2 : q11EdgeS000G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt4 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge8 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge10 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39862345541126886801 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1 * 1195081789313643769140625 := rfl
  have hBridge15 : (q11EdgeS000G028082P06LogP0 * (q11EdgeS000G028082P06LogY ^ 2)) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39862345541126886801 : Int) * 1195081789313643769140625 = (39862345541126886801 : Int) * 1195081789313643769140625 := rfl
  have hBridge19 : (q11EdgeS000G028082P06LogP0 * (q11EdgeS000G028082P06LogY ^ 2)) = q11EdgeS000G028082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 0 q11EdgeS000G028082P06LogP0 q11EdgeS000G028082P06LogP1 q11EdgeS000G028082P06LogP0_exact hBridge19
theorem q11EdgeS000G028082P06LogP2_exact : (q11EdgeS000G028082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P06LogP2 := by
  have hBridge1 : q11EdgeS000G028082P06LogP2 = N3.frac (1589006592040198593693124308942268013601) (1428220483149100434564934649076987671051025390625) := rfl
  have hBridge2 : q11EdgeS000G028082P06LogP1 = N3.frac (39862345541126886801) (1195081789313643769140625) := rfl
  have hBridge3 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt4 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge8 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge10 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge9.trans hBridge8
  have hInt11 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1428220483149100434564934649076987671051025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39862345541126886801 : Int) * (39862345541126886801 : Int) * (1428220483149100434564934649076987671051025390625 : Int) = (1589006592040198593693124308942268013601 : Int) * 1195081789313643769140625 * 1195081789313643769140625 := rfl
  have hBridge15 : (q11EdgeS000G028082P06LogP1 * (q11EdgeS000G028082P06LogY ^ 2)) = N3.frac (1589006592040198593693124308942268013601) (1428220483149100434564934649076987671051025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1428220483149100434564934649076987671051025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1428220483149100434564934649076987671051025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1589006592040198593693124308942268013601 : Int) * 1428220483149100434564934649076987671051025390625 = (1589006592040198593693124308942268013601 : Int) * 1428220483149100434564934649076987671051025390625 := rfl
  have hBridge19 : (q11EdgeS000G028082P06LogP1 * (q11EdgeS000G028082P06LogY ^ 2)) = q11EdgeS000G028082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 1 q11EdgeS000G028082P06LogP1 q11EdgeS000G028082P06LogP2 q11EdgeS000G028082P06LogP1_exact hBridge19
theorem q11EdgeS000G028082P06LogP3_exact : (q11EdgeS000G028082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P06LogP3 := by
  have hBridge1 : q11EdgeS000G028082P06LogP3 = N3.frac (63341529839034840467289477381881943097651769785071455380401) (1706840290536223756579267891786339851836495653453976014196872711181640625) := rfl
  have hBridge2 : q11EdgeS000G028082P06LogP2 = N3.frac (1589006592040198593693124308942268013601) (1428220483149100434564934649076987671051025390625) := rfl
  have hBridge3 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt4 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge8 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge10 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge9.trans hBridge8
  have hInt11 : (1428220483149100434564934649076987671051025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1706840290536223756579267891786339851836495653453976014196872711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1589006592040198593693124308942268013601 : Int) * (39862345541126886801 : Int) * (1706840290536223756579267891786339851836495653453976014196872711181640625 : Int) = (63341529839034840467289477381881943097651769785071455380401 : Int) * 1428220483149100434564934649076987671051025390625 * 1195081789313643769140625 := rfl
  have hBridge15 : (q11EdgeS000G028082P06LogP2 * (q11EdgeS000G028082P06LogY ^ 2)) = N3.frac (63341529839034840467289477381881943097651769785071455380401) (1706840290536223756579267891786339851836495653453976014196872711181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1706840290536223756579267891786339851836495653453976014196872711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1706840290536223756579267891786339851836495653453976014196872711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63341529839034840467289477381881943097651769785071455380401 : Int) * 1706840290536223756579267891786339851836495653453976014196872711181640625 = (63341529839034840467289477381881943097651769785071455380401 : Int) * 1706840290536223756579267891786339851836495653453976014196872711181640625 := rfl
  have hBridge19 : (q11EdgeS000G028082P06LogP2 * (q11EdgeS000G028082P06LogY ^ 2)) = q11EdgeS000G028082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 2 q11EdgeS000G028082P06LogP2 q11EdgeS000G028082P06LogP3 q11EdgeS000G028082P06LogP2_exact hBridge19
theorem q11EdgeS000G028082P06LogP4_exact : (q11EdgeS000G028082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P06LogP4 := by
  have hBridge1 : q11EdgeS000G028082P06LogP4 = N3.frac (2524941949547206124736624230904321735553043607982026721429324435671574320987201) (2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625) := rfl
  have hBridge2 : q11EdgeS000G028082P06LogP3 = N3.frac (63341529839034840467289477381881943097651769785071455380401) (1706840290536223756579267891786339851836495653453976014196872711181640625) := rfl
  have hBridge3 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt4 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge8 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge10 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge9.trans hBridge8
  have hInt11 : (1706840290536223756579267891786339851836495653453976014196872711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63341529839034840467289477381881943097651769785071455380401 : Int) * (39862345541126886801 : Int) * (2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625 : Int) = (2524941949547206124736624230904321735553043607982026721429324435671574320987201 : Int) * 1706840290536223756579267891786339851836495653453976014196872711181640625 * 1195081789313643769140625 := rfl
  have hBridge15 : (q11EdgeS000G028082P06LogP3 * (q11EdgeS000G028082P06LogY ^ 2)) = N3.frac (2524941949547206124736624230904321735553043607982026721429324435671574320987201) (2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2524941949547206124736624230904321735553043607982026721429324435671574320987201 : Int) * 2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625 = (2524941949547206124736624230904321735553043607982026721429324435671574320987201 : Int) * 2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625 := rfl
  have hBridge19 : (q11EdgeS000G028082P06LogP3 * (q11EdgeS000G028082P06LogY ^ 2)) = q11EdgeS000G028082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 3 q11EdgeS000G028082P06LogP3 q11EdgeS000G028082P06LogP4 q11EdgeS000G028082P06LogP3_exact hBridge19
theorem q11EdgeS000G028082P06LogP5_exact : (q11EdgeS000G028082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P06LogP5 := by
  have hBridge1 : q11EdgeS000G028082P06LogP5 = N3.frac (100650108464137300842091611093836881149050783757719988556341417501113807099887750852644554096834001) (2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625) := rfl
  have hBridge2 : q11EdgeS000G028082P06LogP4 = N3.frac (2524941949547206124736624230904321735553043607982026721429324435671574320987201) (2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625) := rfl
  have hBridge3 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt4 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge8 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge10 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge9.trans hBridge8
  have hInt11 : (2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2524941949547206124736624230904321735553043607982026721429324435671574320987201 : Int) * (39862345541126886801 : Int) * (2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625 : Int) = (100650108464137300842091611093836881149050783757719988556341417501113807099887750852644554096834001 : Int) * 2039813748486649878361912658323794030504265482147855794375418144279505424224771559238433837890625 * 1195081789313643769140625 := rfl
  have hBridge15 : (q11EdgeS000G028082P06LogP4 * (q11EdgeS000G028082P06LogY ^ 2)) = N3.frac (100650108464137300842091611093836881149050783757719988556341417501113807099887750852644554096834001) (2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100650108464137300842091611093836881149050783757719988556341417501113807099887750852644554096834001 : Int) * 2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625 = (100650108464137300842091611093836881149050783757719988556341417501113807099887750852644554096834001 : Int) * 2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625 := rfl
  have hBridge19 : (q11EdgeS000G028082P06LogP4 * (q11EdgeS000G028082P06LogY ^ 2)) = q11EdgeS000G028082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 4 q11EdgeS000G028082P06LogP4 q11EdgeS000G028082P06LogP5 q11EdgeS000G028082P06LogP4_exact hBridge19
theorem q11EdgeS000G028082P06LogP6_exact : (q11EdgeS000G028082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P06LogP6 := by
  have hBridge1 : q11EdgeS000G028082P06LogP6 = N3.frac (4012149402349341062917843483928542342533844538971924868293007179600814101712266371721270433224641211838958251614920801) (2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625) := rfl
  have hBridge2 : q11EdgeS000G028082P06LogP5 = N3.frac (100650108464137300842091611093836881149050783757719988556341417501113807099887750852644554096834001) (2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625) := rfl
  have hBridge3 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hInt4 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge8 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge10 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge9.trans hBridge8
  have hInt11 : (2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100650108464137300842091611093836881149050783757719988556341417501113807099887750852644554096834001 : Int) * (39862345541126886801 : Int) * (2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625 : Int) = (4012149402349341062917843483928542342533844538971924868293007179600814101712266371721270433224641211838958251614920801 : Int) * 2437744264407996451669606691585102482592686114220049397193308893532048827224596980380093693829621770419180393218994140625 * 1195081789313643769140625 := rfl
  have hBridge15 : (q11EdgeS000G028082P06LogP5 * (q11EdgeS000G028082P06LogY ^ 2)) = N3.frac (4012149402349341062917843483928542342533844538971924868293007179600814101712266371721270433224641211838958251614920801) (2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4012149402349341062917843483928542342533844538971924868293007179600814101712266371721270433224641211838958251614920801 : Int) * 2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625 = (4012149402349341062917843483928542342533844538971924868293007179600814101712266371721270433224641211838958251614920801 : Int) * 2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625 := rfl
  have hBridge19 : (q11EdgeS000G028082P06LogP5 * (q11EdgeS000G028082P06LogY ^ 2)) = q11EdgeS000G028082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06LogY ^ 2) 5 q11EdgeS000G028082P06LogP5 q11EdgeS000G028082P06LogP6 q11EdgeS000G028082P06LogP5_exact hBridge19
def q11EdgeS000G028082P06LogPositive : QI := ⟨((749422988819 : Rat) / 1099511627776), ((749422988821 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P06LogPositive_exact : logPos q11EdgeS000G028082P06LogArgument q11EdgeS000G028082P06LogK = q11EdgeS000G028082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082P06LogArgument q11EdgeS000G028082P06LogK q11EdgeS000G028082P06LogDown q11EdgeS000G028082P06LogUp q11EdgeS000G028082P06LogY q11EdgeS000G028082P06LogH0 q11EdgeS000G028082P06LogP6 q11EdgeS000G028082P06LogPositive
    q11EdgeS000G028082P06LogDown_exact q11EdgeS000G028082P06LogUp_exact q11EdgeS000G028082P06LogY_exact q11EdgeS000G028082P06LogH0_exact q11EdgeS000G028082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P06LogDown = N3.frac (543442150487) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G028082P06LogUp = N3.frac (1086884300975) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P06LogY = N3.frac (-6313663401) (1093197964375) := rfl
  have hBridge7 : q11EdgeS000G028082P06LogH0 = N3.frac (187708395403036665261671281063177727094983323978193077983674878709007859923742955097544217820177788773582035254375004791132) (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125) := rfl
  have hBridge8 : q11EdgeS000G028082P06LogP6 = N3.frac (4012149402349341062917843483928542342533844538971924868293007179600814101712266371721270433224641211838958251614920801) (2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (543442150487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543442150486 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1093197964375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1093197964374 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6313663401 : Int) * 1 < (0 : Int) * 1093197964375 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6313663400 rfl
  have hBridge16 : q11EdgeS000G028082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082P06LogY) = N3.frac (6313663401) (1093197964375) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6313663401) (1093197964375))
  have hInt18 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6313663401 : Int) * (187708395403036665261671281063177727094983323978193077983674878709007859923742955097544217820177788773582035254375004791132 : Int) * (205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 : Int) = (-1185127626116589237723702055341369584317962263306443358577066957188177054221870546530951313030428504292873571656639192878969757759932 : Int) * 1093197964375 * 187706308359415726778559715252052891159636830794943803583884784801967759696293967489267214424880876322276890277862548828125 := rfl
  have hBridge22 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0) = N3.frac (-1185127626116589237723702055341369584317962263306443358577066957188177054221870546530951313030428504292873571656639192878969757759932) (205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1185127626116589237723702055341369584317962263306443358577066957188177054221870546530951313030428504292873571656639192878969757759932 : Int) * (205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 : Int) = (-2370255252233178475447404110682739168635924526612886717154133914376354108443741093061902626060857008585747143313278385757939515519864 : Int) * 1 * 205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) = N3.frac (-2370255252233178475447404110682739168635924526612886717154133914376354108443741093061902626060857008585747143313278385757939515519864) (205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3184817759057252022837458871702426012276436916240355098422843330703809338639521488456066459267139802698562102325964678557479459186652093194425106048583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6313663401 : Int) * (4012149402349341062917843483928542342533844538971924868293007179600814101712266371721270433224641211838958251614920801 : Int) * (3184817759057252022837458871702426012276436916240355098422843330703809338639521488456066459267139802698562102325964678557479459186652093194425106048583984375 : Int) = (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201 : Int) * 1093197964375 * 2913303777397780724656829949928551807157619247593336974578688444425973310703843843732337044370413235657706675855393996243947185575962066650390625 := rfl
  have hBridge32 : ((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) = N3.frac (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201) (3184817759057252022837458871702426012276436916240355098422843330703809338639521488456066459267139802698562102325964678557479459186652093194425106048583984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1093197964375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6313663401 : Int) * (-6313663401 : Int) * (1195081789313643769140625 : Int) = (39862345541126886801 : Int) * 1093197964375 * 1093197964375 := rfl
  have hBridge37 : (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) = N3.frac (39862345541126886801) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082P06LogY ^ 2) = (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogY) := pow_two q11EdgeS000G028082P06LogY
  have hBridge39 : (q11EdgeS000G028082P06LogY ^ 2) = N3.frac (39862345541126886801) (1195081789313643769140625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1195081789313643769140625 - (39862345541126886801 : Int) * 1) * (1195081789313643769140625 : Int) = (1195041926968102642253824 : Int) * 1 * 1195081789313643769140625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2)) = N3.frac (1195041926968102642253824) (1195081789313643769140625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3184817759057252022837458871702426012276436916240355098422843330703809338639521488456066459267139802698562102325964678557479459186652093194425106048583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1195081789313643769140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3184711528415021276741765497936935386403559970654233428299111391462158469615412207027502172185765129423165242142612500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1195041926968102642253824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201 : Int) * 1195081789313643769140625 * (3184711528415021276741765497936935386403559970654233428299111391462158469615412207027502172185765129423165242142612500000000000000000000000000000000000000000 : Int) = (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201 : Int) * 3184817759057252022837458871702426012276436916240355098422843330703809338639521488456066459267139802698562102325964678557479459186652093194425106048583984375 * (1195041926968102642253824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))) = N3.frac (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201) (3184711528415021276741765497936935386403559970654233428299111391462158469615412207027502172185765129423165242142612500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3184711528415021276741765497936935386403559970654233428299111391462158469615412207027502172185765129423165242142612500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1592355764207510638370882748968467693201779985327116714149555695731079234807706103513751086092882564711582621071306250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201 : Int) * (1592355764207510638370882748968467693201779985327116714149555695731079234807706103513751086092882564711582621071306250000000000000000000000000000000000000000 : Int) = (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201 : Int) * 1 * 3184711528415021276741765497936935386403559970654233428299111391462158469615412207027502172185765129423165242142612500000000000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2)))) = N3.frac (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201) (1592355764207510638370882748968467693201779985327116714149555695731079234807706103513751086092882564711582621071306250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G028082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G028082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G028082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1086884300975 : Int) * 549755813888 - (543442150487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G028082P06LogUp - q11EdgeS000G028082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086884300974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (543442150487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1086884300974 : Int) = (1 : Int) * 1099511627776 * (543442150487 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082P06LogUp - q11EdgeS000G028082P06LogDown) / q11EdgeS000G028082P06LogDown) = N3.frac (1) (1086884300974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1592355764207510638370882748968467693201779985327116714149555695731079234807706103513751086092882564711582621071306250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2370255252233178475447404110682739168635924526612886717154133914376354108443741093061902626060857008585747143313278385757939515519864 : Int) * 1592355764207510638370882748968467693201779985327116714149555695731079234807706103513751086092882564711582621071306250000000000000000000000000000000000000000 - (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201 : Int) * 205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875) * (24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000 : Int) = (-283255440403500377890335367531264570549528309817062736380027258211440036434483937184199425245873193649546375132799324797411520136023462361063107091324680689 : Int) * 205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 * 1592355764207510638370882748968467693201779985327116714149555695731079234807706103513751086092882564711582621071306250000000000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))))) = N3.frac (-283255440403500377890335367531264570549528309817062736380027258211440036434483937184199425245873193649546375132799324797411520136023462361063107091324680689) (24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-283255440403500377890335367531264570549528309817062736380027258211440036434483937184199425245873193649546375132799324797411520136023462361063107091324680689 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000) * (24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000 : Int) = (16714292949092220975537250862711819561183296967167974501958795786882326070315607282402974981252600285861492707511625573443063089383862263888936892908675319311 : Int) * 24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))))) + ((q11EdgeS000G028082P06LogK : Rat) * L2.lo)) = N3.frac (16714292949092220975537250862711819561183296967167974501958795786882326070315607282402974981252600285861492707511625573443063089383862263888936892908675319311) (24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1592355764207510638370882748968467693201779985327116714149555695731079234807706103513751086092882564711582621071306250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2370255252233178475447404110682739168635924526612886717154133914376354108443741093061902626060857008585747143313278385757939515519864 : Int) * 1592355764207510638370882748968467693201779985327116714149555695731079234807706103513751086092882564711582621071306250000000000000000000000000000000000000000 + (25331360840957058085410826674325969487334739869530760207463304774075893783785427623899646507473831630543918619188074606787304201 : Int) * 205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875) * (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 : Int) = (-1416277202017501889451676833755293283240254603932046374053936990007650242264682613971648191021678325544776021583451061836087529576353844450352046011378556491 : Int) * 205200154198859318378682657107923860655548416589308879120422676300046092394367733490859348469706410347379232916864566504955291748046875 * 1592355764207510638370882748968467693201779985327116714149555695731079234807706103513751086092882564711582621071306250000000000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))))) = N3.frac (-1416277202017501889451676833755293283240254603932046374053936990007650242264682613971648191021678325544776021583451061836087529576353844450352046011378556491) (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086884300974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1416277202017501889451676833755293283240254603932046374053936990007650242264682613971648191021678325544776021583451061836087529576353844450352046011378556491 : Int) * 1086884300974 + (1 : Int) * 122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000) * (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 : Int) = (-1416277201904691911670139828578807682492617493663420253068891806127377264292779605955468511029245069018279166650516686836087529576353844450352046011378556491 : Int) * 122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 * 1086884300974 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))))) + ((q11EdgeS000G028082P06LogUp - q11EdgeS000G028082P06LogDown) / q11EdgeS000G028082P06LogDown)) = N3.frac (-1416277201904691911670139828578807682492617493663420253068891806127377264292779605955468511029245069018279166650516686836087529576353844450352046011378556491) (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1416277201904691911670139828578807682492617493663420253068891806127377264292779605955468511029245069018279166650516686836087529576353844450352046011378556491 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000) * (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 : Int) = (83571464745573914855590402716480591295326066862932337951001760478211641256447192280551696622543315698507475080200759761849077379845565368049647953988621443509 : Int) * 122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))))) + ((q11EdgeS000G028082P06LogUp - q11EdgeS000G028082P06LogDown) / q11EdgeS000G028082P06LogDown)) + ((q11EdgeS000G028082P06LogK : Rat) * L2.hi)) = N3.frac (83571464745573914855590402716480591295326066862932337951001760478211641256447192280551696622543315698507475080200759761849077379845565368049647953988621443509) (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749422988819 : Int) * 24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000 ≤ (16714292949092220975537250862711819561183296967167974501958795786882326070315607282402974981252600285861492707511625573443063089383862263888936892908675319311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17753525103110904951851430792272495550856364251176798378125590699196251972046115613723898724594995813150529729899525513913782674305467200157391647514176782336 rfl
  have hInt115 : (16714292949092220975537250862711819561183296967167974501958795786882326070315607282402974981252600285861492707511625573443063089383862263888936892908675319311 : Int) * 1099511627776 < ((749422988819 : Int)+1) * 24522278768795663830911594334114402475307411774037597397903157714258620216038673994111766725830391496558372364498116250000000000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6768753665684758879060163541841906924451047522860799019777567015062368243992558380387868001235395683407842634598590736086217325694532799842608352485823217663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))))) + ((q11EdgeS000G028082P06LogK : Rat) * L2.lo))) = N3.frac (749422988819) 1099511627776 := root129_rdn_cert (749422988819 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749422988821 : Int)-1) * 122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 < (83571464745573914855590402716480591295326066862932337951001760478211641256447192280551696622543315698507475080200759761849077379845565368049647953988621443509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90192114106341009003981202768506217157975172113089917562472395543924412090021116758935042026767574151949817948549548557778633319280964273777115134839419305983 rfl
  have hInt119 : (83571464745573914855590402716480591295326066862932337951001760478211641256447192280551696622543315698507475080200759761849077379845565368049647953988621443509 : Int) * 1099511627776 ≤ (749422988821 : Int) * 122611393843978319154557971670572012376537058870187986989515788571293101080193369970558833629151957482791861822490581250000000000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32419279737637310150576768902065795218561886757098069427043393027368688990172253211623791602384383330842043873941032692221366680719035726222884865160580694016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))))) + ((q11EdgeS000G028082P06LogUp - q11EdgeS000G028082P06LogDown) / q11EdgeS000G028082P06LogDown)) + ((q11EdgeS000G028082P06LogK : Rat) * L2.hi))) = N3.frac (749422988821) 1099511627776 := root129_rup_cert (749422988821 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082P06LogPositive.lo = N3.frac (749422988819) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G028082P06LogPositive.hi = N3.frac (749422988821) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749422988819 : Int) * 1099511627776 = (749422988819 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))))) + ((q11EdgeS000G028082P06LogK : Rat) * L2.lo))) = q11EdgeS000G028082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749422988821 : Int) * 1099511627776 = (749422988821 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082P06LogY * q11EdgeS000G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P06LogY) * q11EdgeS000G028082P06LogP6) / ((1 : Rat) - (q11EdgeS000G028082P06LogY ^ 2))))) + ((q11EdgeS000G028082P06LogUp - q11EdgeS000G028082P06LogDown) / q11EdgeS000G028082P06LogDown)) + ((q11EdgeS000G028082P06LogK : Rat) * L2.hi))) = q11EdgeS000G028082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082P06LogValue : QI := ⟨((749422988819 : Rat) / 1099511627776), ((749422988821 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P06LogValue_exact : logI q11EdgeS000G028082P06LogArgument = q11EdgeS000G028082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082P06LogArgument q11EdgeS000G028082P06LogK q11EdgeS000G028082P06LogPositive q11EdgeS000G028082P06LogValue q11EdgeS000G028082P06LogK_exact q11EdgeS000G028082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P06LogArgument = N3.frac (49473035821995086848836983128032209181893761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (49473035821995086848836983128032209181893761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49473035821995086848836983128032209181893760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P06LogPositive.lo = N3.frac (749422988819) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082P06LogPositive.hi = N3.frac (749422988821) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082P06LogValue.lo = N3.frac (749422988819) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082P06LogValue.hi = N3.frac (749422988821) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749422988819 : Int) * 1099511627776 = (749422988819 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082P06LogPositive.lo = q11EdgeS000G028082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749422988821 : Int) * 1099511627776 = (749422988821 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082P06LogPositive.hi = q11EdgeS000G028082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082P06AtanMagnitude : Rat := ((7029251148264247765569 : Rat) / 250328018050000000000)
def q11EdgeS000G028082P06AtanReduced : Rat := ((250328018050000000000 : Rat) / 7029251148264247765569)
def q11EdgeS000G028082P06AtanRatio : Rat := ((250328018050000000000 : Rat) / 7029251148264247765569)
def q11EdgeS000G028082P06AtanDown : Rat := ((4894521493 : Rat) / 137438953472)
def q11EdgeS000G028082P06AtanUp : Rat := ((39156171945 : Rat) / 1099511627776)
def q11EdgeS000G028082P06AtanIndex : Nat := 0
theorem q11EdgeS000G028082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082P06AtanArgument = q11EdgeS000G028082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082P06AtanArgument = N3.frac (7029251148264247765569) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (7029251148264247765569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029251148264247765569 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082P06AtanMagnitude = N3.frac (7029251148264247765569) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7029251148264247765569 : Int) * 250328018050000000000 = (7029251148264247765569 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082P06AtanArgument = q11EdgeS000G028082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082P06AtanMagnitude = q11EdgeS000G028082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G028082P06AtanMagnitude = N3.frac (7029251148264247765569) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (7029251148264247765569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6778923130214247765568 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (7029251148264247765569 : Int) = (250328018050000000000 : Int) * 1 * (7029251148264247765569 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082P06AtanMagnitude) = N3.frac (250328018050000000000) (7029251148264247765569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082P06AtanReduced = N3.frac (250328018050000000000) (7029251148264247765569) := rfl
  have hInt14 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 7029251148264247765569 = (250328018050000000000 : Int) * 7029251148264247765569 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082P06AtanMagnitude) = q11EdgeS000G028082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082P06AtanIndex_exact : atIdx q11EdgeS000G028082P06AtanReduced = q11EdgeS000G028082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G028082P06AtanReduced = N3.frac (250328018050000000000) (7029251148264247765569) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7029251148264247765569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7029251148264247765568 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 7029251148264247765569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5026627003864247765568 rfl
  have hBridge13 : q11EdgeS000G028082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082P06AtanIndex]
theorem q11EdgeS000G028082P06AtanRatio_exact : (q11EdgeS000G028082P06AtanReduced - (q11EdgeS000G028082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082P06AtanReduced * ((q11EdgeS000G028082P06AtanIndex : Rat) / 4)) = q11EdgeS000G028082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G028082P06AtanReduced = N3.frac (250328018050000000000) (7029251148264247765569) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 7029251148264247765569) * (7029251148264247765569 : Int) = (250328018050000000000 : Int) * 7029251148264247765569 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082P06AtanReduced - ((q11EdgeS000G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (7029251148264247765569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7029251148264247765569 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082P06AtanReduced * ((q11EdgeS000G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082P06AtanReduced * ((q11EdgeS000G028082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (7029251148264247765569 : Int) = (250328018050000000000 : Int) * 7029251148264247765569 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P06AtanReduced - ((q11EdgeS000G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P06AtanReduced * ((q11EdgeS000G028082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (7029251148264247765569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082P06AtanRatio = N3.frac (250328018050000000000) (7029251148264247765569) := rfl
  have hInt35 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7029251148264247765569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 7029251148264247765569 = (250328018050000000000 : Int) * 7029251148264247765569 := rfl
  have hBridge38 : ((q11EdgeS000G028082P06AtanReduced - ((q11EdgeS000G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P06AtanReduced * ((q11EdgeS000G028082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082P06AtanDown_exact : rdn q11EdgeS000G028082P06AtanRatio = q11EdgeS000G028082P06AtanDown := by
  have hBridge1 : q11EdgeS000G028082P06AtanRatio = N3.frac (250328018050000000000) (7029251148264247765569) := rfl
  have hInt2 : 0 < (7029251148264247765569 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39156171944 : Int) * 7029251148264247765569 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5101086700362433003864 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((39156171944 : Int)+1) * 7029251148264247765569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1928164447901814761704 rfl
  have hBridge5 : (rdn q11EdgeS000G028082P06AtanRatio) = N3.frac (39156171944) 1099511627776 := root129_rdn_cert (39156171944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39156171944 : Int) * 137438953472 = (4894521493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082P06AtanRatio) = q11EdgeS000G028082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082P06AtanUp_exact : rup q11EdgeS000G028082P06AtanRatio = q11EdgeS000G028082P06AtanUp := by
  have hBridge1 : q11EdgeS000G028082P06AtanRatio = N3.frac (250328018050000000000) (7029251148264247765569) := rfl
  have hInt2 : 0 < (7029251148264247765569 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39156171945 : Int)-1) * 7029251148264247765569 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5101086700362433003863 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (39156171945 : Int) * 7029251148264247765569 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1928164447901814761705 rfl
  have hBridge5 : (rup q11EdgeS000G028082P06AtanRatio) = N3.frac (39156171945) 1099511627776 := root129_rup_cert (39156171945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P06AtanUp = N3.frac (39156171945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39156171945 : Int) * 1099511627776 = (39156171945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082P06AtanRatio) = q11EdgeS000G028082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082P06AtanH0 : Rat := ((8329484783891505262638093620916602738520619695967823888291435905218935414226646856116508411563349093674538132203837 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G028082P06AtanH1 : Rat := ((146936740272518590572081563055637246496850824158147334884273321140947736119960655198024584027 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G028082P06AtanH2 : Rat := ((4666583715005250875538284219990292128799960303506081675046485418878797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G028082P06AtanH3 : Rat := ((35289572319570907209644763897288298423026924175 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G028082P06AtanH4 : Rat := ((207568518180455438861183 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G028082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P06AtanP1 : Rat := ((23956340645438949049 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G028082P06AtanP2 : Rat := ((573906257120310241912478269477618004401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G028082P06AtanP3 : Rat := ((13748693794123024509115795359038365394235831328462096764649 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G028082P06AtanP4 : Rat := ((329368391961843650243984404768513231212021798813715202308236681865993655368801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G028082P06AtanP5 : Rat := ((7890461395678382269897438277263350909548810379531452370467757856276281345795723321680813943220249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G028082P06AtanP6 : Rat := ((189026581044556967045995599190212734622662830910866943813695005277935165149916138856349965684968887667643073296093201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G028082P06AtanH6_exact : hsum (-q11EdgeS000G028082P06AtanDown ^ 2) 6 0 = q11EdgeS000G028082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge8 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (-23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082P06AtanH5_exact : hsum (-q11EdgeS000G028082P06AtanDown ^ 2) 5 1 = q11EdgeS000G028082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge8 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (-23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23956340645438949049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH6)) = q11EdgeS000G028082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P06AtanDown ^ 2) 5 0 q11EdgeS000G028082P06AtanH6 q11EdgeS000G028082P06AtanH5 q11EdgeS000G028082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_094890d0d473392a : q11EdgeS000G028082P06AtanH4 = N3.frac (207568518180455438861183) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanH4_exact : hsum (-q11EdgeS000G028082P06AtanDown ^ 2) 4 2 = q11EdgeS000G028082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge8 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (-23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P06AtanH4 = N3.frac (207568518180455438861183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_094890d0d473392a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23956340645438949049 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-23956340645438949049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH5) = N3.frac (-23956340645438949049) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-23956340645438949049 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207568518180455438861183 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH5)) = N3.frac (207568518180455438861183) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207568518180455438861183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207568518180455438861183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH5)) = q11EdgeS000G028082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P06AtanDown ^ 2) 4 1 q11EdgeS000G028082P06AtanH5 q11EdgeS000G028082P06AtanH4 q11EdgeS000G028082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b640be25a016752d : q11EdgeS000G028082P06AtanH3 = N3.frac (35289572319570907209644763897288298423026924175) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanH3_exact : hsum (-q11EdgeS000G028082P06AtanDown ^ 2) 3 3 = q11EdgeS000G028082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge8 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (-23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P06AtanH3 = N3.frac (35289572319570907209644763897288298423026924175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b640be25a016752d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P06AtanH4 = N3.frac (207568518180455438861183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_094890d0d473392a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23956340645438949049 : Int) * (207568518180455438861183 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-4972582128799978078259120940958028920864967 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH4) = N3.frac (-4972582128799978078259120940958028920864967) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-4972582128799978078259120940958028920864967 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35289572319570907209644763897288298423026924175 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH4)) = N3.frac (35289572319570907209644763897288298423026924175) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35289572319570907209644763897288298423026924175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35289572319570907209644763897288298423026924175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH4)) = q11EdgeS000G028082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P06AtanDown ^ 2) 3 2 q11EdgeS000G028082P06AtanH4 q11EdgeS000G028082P06AtanH3 q11EdgeS000G028082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bb6c378ac49e4c70 : q11EdgeS000G028082P06AtanH2 = N3.frac (4666583715005250875538284219990292128799960303506081675046485418878797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanH2_exact : hsum (-q11EdgeS000G028082P06AtanDown ^ 2) 2 4 = q11EdgeS000G028082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge8 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (-23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P06AtanH2 = N3.frac (4666583715005250875538284219990292128799960303506081675046485418878797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bb6c378ac49e4c70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P06AtanH3 = N3.frac (35289572319570907209644763897288298423026924175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b640be25a016752d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23956340645438949049 : Int) * (35289572319570907209644763897288298423026924175 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-845409015719493777555228767171777081534993539814501460943011359575 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH3) = N3.frac (-845409015719493777555228767171777081534993539814501460943011359575) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-845409015719493777555228767171777081534993539814501460943011359575 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666583715005250875538284219990292128799960303506081675046485418878797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH3)) = N3.frac (4666583715005250875538284219990292128799960303506081675046485418878797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666583715005250875538284219990292128799960303506081675046485418878797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666583715005250875538284219990292128799960303506081675046485418878797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH3)) = q11EdgeS000G028082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P06AtanDown ^ 2) 2 3 q11EdgeS000G028082P06AtanH3 q11EdgeS000G028082P06AtanH2 q11EdgeS000G028082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93ec7c7c4f549729 : q11EdgeS000G028082P06AtanH1 = N3.frac (146936740272518590572081563055637246496850824158147334884273321140947736119960655198024584027) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanH1_exact : hsum (-q11EdgeS000G028082P06AtanDown ^ 2) 1 5 = q11EdgeS000G028082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge8 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (-23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P06AtanH1 = N3.frac (146936740272518590572081563055637246496850824158147334884273321140947736119960655198024584027) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_93ec7c7c4f549729
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P06AtanH2 = N3.frac (4666583715005250875538284219990292128799960303506081675046485418878797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bb6c378ac49e4c70
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23956340645438949049 : Int) * (4666583715005250875538284219990292128799960303506081675046485418878797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-111794269127123780421860076414739504052050509612438208523067546821663956705213279589414053 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH2) = N3.frac (-111794269127123780421860076414739504052050509612438208523067546821663956705213279589414053) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-111794269127123780421860076414739504052050509612438208523067546821663956705213279589414053 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146936740272518590572081563055637246496850824158147334884273321140947736119960655198024584027 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH2)) = N3.frac (146936740272518590572081563055637246496850824158147334884273321140947736119960655198024584027) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146936740272518590572081563055637246496850824158147334884273321140947736119960655198024584027 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146936740272518590572081563055637246496850824158147334884273321140947736119960655198024584027 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH2)) = q11EdgeS000G028082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P06AtanDown ^ 2) 1 4 q11EdgeS000G028082P06AtanH2 q11EdgeS000G028082P06AtanH1 q11EdgeS000G028082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3cfac28816a5722c : q11EdgeS000G028082P06AtanH0 = N3.frac (8329484783891505262638093620916602738520619695967823888291435905218935414226646856116508411563349093674538132203837) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanH0_exact : hsum (-q11EdgeS000G028082P06AtanDown ^ 2) 0 6 = q11EdgeS000G028082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge8 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (-23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P06AtanH0 = N3.frac (8329484783891505262638093620916602738520619695967823888291435905218935414226646856116508411563349093674538132203837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3cfac28816a5722c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P06AtanH1 = N3.frac (146936740272518590572081563055637246496850824158147334884273321140947736119960655198024584027) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_93ec7c7c4f549729
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23956340645438949049 : Int) * (146936740272518590572081563055637246496850824158147334884273321140947736119960655198024584027 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3520066603298843230245853387451328532682096766720344157345628332787360324002238643649826545551827675252272240323 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH1) = N3.frac (-3520066603298843230245853387451328532682096766720344157345628332787360324002238643649826545551827675252272240323) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3520066603298843230245853387451328532682096766720344157345628332787360324002238643649826545551827675252272240323 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329484783891505262638093620916602738520619695967823888291435905218935414226646856116508411563349093674538132203837 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH1)) = N3.frac (8329484783891505262638093620916602738520619695967823888291435905218935414226646856116508411563349093674538132203837) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329484783891505262638093620916602738520619695967823888291435905218935414226646856116508411563349093674538132203837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329484783891505262638093620916602738520619695967823888291435905218935414226646856116508411563349093674538132203837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P06AtanDown ^ 2)) * q11EdgeS000G028082P06AtanH1)) = q11EdgeS000G028082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P06AtanDown ^ 2) 0 5 q11EdgeS000G028082P06AtanH1 q11EdgeS000G028082P06AtanH0 q11EdgeS000G028082P06AtanH1_exact hBridge33
theorem q11EdgeS000G028082P06AtanP0_exact : (q11EdgeS000G028082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ba33e21823f6aacc : q11EdgeS000G028082P06AtanP1 = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanP1_exact : (q11EdgeS000G028082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G028082P06AtanP1 = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ba33e21823f6aacc
  have hBridge2 : q11EdgeS000G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge10 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23956340645438949049 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P06AtanP0 * (q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23956340645438949049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (23956340645438949049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P06AtanP0 * (q11EdgeS000G028082P06AtanDown ^ 2)) = q11EdgeS000G028082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06AtanDown ^ 2) 0 q11EdgeS000G028082P06AtanP0 q11EdgeS000G028082P06AtanP1 q11EdgeS000G028082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e803514cca12fc85 : q11EdgeS000G028082P06AtanP2 = N3.frac (573906257120310241912478269477618004401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanP2_exact : (q11EdgeS000G028082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G028082P06AtanP2 = N3.frac (573906257120310241912478269477618004401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e803514cca12fc85
  have hBridge2 : q11EdgeS000G028082P06AtanP1 = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ba33e21823f6aacc
  have hBridge3 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge10 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23956340645438949049 : Int) * (23956340645438949049 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (573906257120310241912478269477618004401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P06AtanP1 * (q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (573906257120310241912478269477618004401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (573906257120310241912478269477618004401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (573906257120310241912478269477618004401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P06AtanP1 * (q11EdgeS000G028082P06AtanDown ^ 2)) = q11EdgeS000G028082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06AtanDown ^ 2) 1 q11EdgeS000G028082P06AtanP1 q11EdgeS000G028082P06AtanP2 q11EdgeS000G028082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f1e59ca800f68910 : q11EdgeS000G028082P06AtanP3 = N3.frac (13748693794123024509115795359038365394235831328462096764649) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanP3_exact : (q11EdgeS000G028082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G028082P06AtanP3 = N3.frac (13748693794123024509115795359038365394235831328462096764649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f1e59ca800f68910
  have hBridge2 : q11EdgeS000G028082P06AtanP2 = N3.frac (573906257120310241912478269477618004401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e803514cca12fc85
  have hBridge3 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge10 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (573906257120310241912478269477618004401 : Int) * (23956340645438949049 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (13748693794123024509115795359038365394235831328462096764649 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P06AtanP2 * (q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (13748693794123024509115795359038365394235831328462096764649) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13748693794123024509115795359038365394235831328462096764649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (13748693794123024509115795359038365394235831328462096764649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P06AtanP2 * (q11EdgeS000G028082P06AtanDown ^ 2)) = q11EdgeS000G028082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06AtanDown ^ 2) 2 q11EdgeS000G028082P06AtanP2 q11EdgeS000G028082P06AtanP3 q11EdgeS000G028082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_677dd23abfb980f7 : q11EdgeS000G028082P06AtanP4 = N3.frac (329368391961843650243984404768513231212021798813715202308236681865993655368801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanP4_exact : (q11EdgeS000G028082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G028082P06AtanP4 = N3.frac (329368391961843650243984404768513231212021798813715202308236681865993655368801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_677dd23abfb980f7
  have hBridge2 : q11EdgeS000G028082P06AtanP3 = N3.frac (13748693794123024509115795359038365394235831328462096764649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f1e59ca800f68910
  have hBridge3 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge10 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13748693794123024509115795359038365394235831328462096764649 : Int) * (23956340645438949049 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (329368391961843650243984404768513231212021798813715202308236681865993655368801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P06AtanP3 * (q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (329368391961843650243984404768513231212021798813715202308236681865993655368801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329368391961843650243984404768513231212021798813715202308236681865993655368801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (329368391961843650243984404768513231212021798813715202308236681865993655368801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P06AtanP3 * (q11EdgeS000G028082P06AtanDown ^ 2)) = q11EdgeS000G028082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06AtanDown ^ 2) 3 q11EdgeS000G028082P06AtanP3 q11EdgeS000G028082P06AtanP4 q11EdgeS000G028082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c4bae820f0358fa0 : q11EdgeS000G028082P06AtanP5 = N3.frac (7890461395678382269897438277263350909548810379531452370467757856276281345795723321680813943220249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanP5_exact : (q11EdgeS000G028082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G028082P06AtanP5 = N3.frac (7890461395678382269897438277263350909548810379531452370467757856276281345795723321680813943220249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c4bae820f0358fa0
  have hBridge2 : q11EdgeS000G028082P06AtanP4 = N3.frac (329368391961843650243984404768513231212021798813715202308236681865993655368801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_677dd23abfb980f7
  have hBridge3 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge10 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329368391961843650243984404768513231212021798813715202308236681865993655368801 : Int) * (23956340645438949049 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (7890461395678382269897438277263350909548810379531452370467757856276281345795723321680813943220249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P06AtanP4 * (q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (7890461395678382269897438277263350909548810379531452370467757856276281345795723321680813943220249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7890461395678382269897438277263350909548810379531452370467757856276281345795723321680813943220249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (7890461395678382269897438277263350909548810379531452370467757856276281345795723321680813943220249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P06AtanP4 * (q11EdgeS000G028082P06AtanDown ^ 2)) = q11EdgeS000G028082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06AtanDown ^ 2) 4 q11EdgeS000G028082P06AtanP4 q11EdgeS000G028082P06AtanP5 q11EdgeS000G028082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_740880b35eb089d1 : q11EdgeS000G028082P06AtanP6 = N3.frac (189026581044556967045995599190212734622662830910866943813695005277935165149916138856349965684968887667643073296093201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanP6_exact : (q11EdgeS000G028082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G028082P06AtanP6 = N3.frac (189026581044556967045995599190212734622662830910866943813695005277935165149916138856349965684968887667643073296093201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_740880b35eb089d1
  have hBridge2 : q11EdgeS000G028082P06AtanP5 = N3.frac (7890461395678382269897438277263350909548810379531452370467757856276281345795723321680813943220249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c4bae820f0358fa0
  have hBridge3 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4894521493 : Int) * (4894521493 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23956340645438949049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P06AtanDown ^ 2) = (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanDown) := pow_two q11EdgeS000G028082P06AtanDown
  have hBridge10 : (q11EdgeS000G028082P06AtanDown ^ 2) = N3.frac (23956340645438949049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7890461395678382269897438277263350909548810379531452370467757856276281345795723321680813943220249 : Int) * (23956340645438949049 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (189026581044556967045995599190212734622662830910866943813695005277935165149916138856349965684968887667643073296093201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P06AtanP5 * (q11EdgeS000G028082P06AtanDown ^ 2)) = N3.frac (189026581044556967045995599190212734622662830910866943813695005277935165149916138856349965684968887667643073296093201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189026581044556967045995599190212734622662830910866943813695005277935165149916138856349965684968887667643073296093201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (189026581044556967045995599190212734622662830910866943813695005277935165149916138856349965684968887667643073296093201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P06AtanP5 * (q11EdgeS000G028082P06AtanDown ^ 2)) = q11EdgeS000G028082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P06AtanDown ^ 2) 5 q11EdgeS000G028082P06AtanP5 q11EdgeS000G028082P06AtanP6 q11EdgeS000G028082P06AtanP5_exact hBridge19
def q11EdgeS000G028082P06AtanSeries : QI := ⟨((10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Rat) / (45045 * 2 ^ 481)), ((10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G028082P06AtanShifted : QI := ⟨((10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Rat) / (45045 * 2 ^ 481)), ((10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G028082P06AtanPositive : QI := ⟨((8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G028082P06AtanValue : QI := ⟨((1687969194765 : Rat) / 1099511627776), ((1687969194767 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8d6c1b89b4c3ea26 : q11EdgeS000G028082P06AtanSeries.lo = N3.frac (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9bb673a6d884f70 : q11EdgeS000G028082P06AtanSeries.hi = N3.frac (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanSeries_exact : atser q11EdgeS000G028082P06AtanRatio = q11EdgeS000G028082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082P06AtanRatio q11EdgeS000G028082P06AtanDown q11EdgeS000G028082P06AtanUp q11EdgeS000G028082P06AtanH0 q11EdgeS000G028082P06AtanP6 q11EdgeS000G028082P06AtanSeries
    q11EdgeS000G028082P06AtanDown_exact q11EdgeS000G028082P06AtanUp_exact q11EdgeS000G028082P06AtanH0_exact q11EdgeS000G028082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P06AtanDown = N3.frac (4894521493) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G028082P06AtanUp = N3.frac (39156171945) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P06AtanH0 = N3.frac (8329484783891505262638093620916602738520619695967823888291435905218935414226646856116508411563349093674538132203837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3cfac28816a5722c
  have hBridge7 : q11EdgeS000G028082P06AtanP6 = N3.frac (189026581044556967045995599190212734622662830910866943813695005277935165149916138856349965684968887667643073296093201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_740880b35eb089d1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4894521493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4894521493 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4894521493 : Int) * (8329484783891505262638093620916602738520619695967823888291435905218935414226646856116508411563349093674538132203837 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (40768842300373432688104759108122506464231832125593639457681264085925990255511181010583128932512101870052097234919755653568641 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanH0) = N3.frac (40768842300373432688104759108122506464231832125593639457681264085925990255511181010583128932512101870052097234919755653568641) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4894521493 : Int) * (189026581044556967045995599190212734622662830910866943813695005277935165149916138856349965684968887667643073296093201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (925194663670890465869518179819909624852928470785463023759353591079602104486769108779977346574892687725581662900302525225669093 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanP6) = N3.frac (925194663670890465869518179819909624852928470785463023759353591079602104486769108779977346574892687725581662900302525225669093) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (925194663670890465869518179819909624852928470785463023759353591079602104486769108779977346574892687725581662900302525225669093 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (925194663670890465869518179819909624852928470785463023759353591079602104486769108779977346574892687725581662900302525225669093 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanP6) / (13 : Rat)) = N3.frac (925194663670890465869518179819909624852928470785463023759353591079602104486769108779977346574892687725581662900302525225669093) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((40768842300373432688104759108122506464231832125593639457681264085925990255511181010583128932512101870052097234919755653568641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (925194663670890465869518179819909624852928470785463023759353591079602104486769108779977346574892687725581662900302525225669093 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanH0) - ((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanP6) / (13 : Rat))) = N3.frac (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((40768842300373432688104759108122506464231832125593639457681264085925990255511181010583128932512101870052097234919755653568641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (925194663670890465869518179819909624852928470785463023759353591079602104486769108779977346574892687725581662900302525225669093 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10011321550083448568775663845211188882511276334436975868663492298973274345363307206975989971903420563009319745863633754758120871248988131174307378317 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanH0) + ((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanP6) / (13 : Rat))) = N3.frac (10011321550083448568775663845211188882511276334436975868663492298973274345363307206975989971903420563009319745863633754758120871248988131174307378317) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39156171945 : Int) * 137438953472 - (4894521493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G028082P06AtanUp - q11EdgeS000G028082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10011321550083448568775663845211188882511276334436975868663492298973274345363307206975989971903420563009319745863633754758120871248988131174307378317 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanH0) + ((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P06AtanUp - q11EdgeS000G028082P06AtanDown)) = N3.frac (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082P06AtanSeries.lo = N3.frac (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d6c1b89b4c3ea26
  have hBridge52 : q11EdgeS000G028082P06AtanSeries.hi = N3.frac (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9bb673a6d884f70
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanH0) - ((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanP6) / (13 : Rat))) = q11EdgeS000G028082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanH0) + ((q11EdgeS000G028082P06AtanDown * q11EdgeS000G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P06AtanUp - q11EdgeS000G028082P06AtanDown)) = q11EdgeS000G028082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_32a340b6c3a193e4 : q11EdgeS000G028082P06AtanShifted.lo = N3.frac (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a300f1cf06b099b : q11EdgeS000G028082P06AtanShifted.hi = N3.frac (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanShifted_exact : atanS q11EdgeS000G028082P06AtanReduced = q11EdgeS000G028082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082P06AtanReduced q11EdgeS000G028082P06AtanRatio q11EdgeS000G028082P06AtanIndex q11EdgeS000G028082P06AtanSeries q11EdgeS000G028082P06AtanShifted
    q11EdgeS000G028082P06AtanIndex_exact q11EdgeS000G028082P06AtanRatio_exact q11EdgeS000G028082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P06AtanSeries.lo = N3.frac (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d6c1b89b4c3ea26
  have hBridge5 : q11EdgeS000G028082P06AtanSeries.hi = N3.frac (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9bb673a6d884f70
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082P06AtanSeries.lo) = N3.frac (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082P06AtanSeries.hi) = N3.frac (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082P06AtanShifted.lo = N3.frac (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32a340b6c3a193e4
  have hBridge17 : q11EdgeS000G028082P06AtanShifted.hi = N3.frac (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a300f1cf06b099b
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082P06AtanSeries.lo) = q11EdgeS000G028082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082P06AtanSeries.hi) = q11EdgeS000G028082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aa675eafe4665963 : q11EdgeS000G028082P06AtanPositive.lo = N3.frac (8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11600c945a8888f9 : q11EdgeS000G028082P06AtanPositive.hi = N3.frac (8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P06AtanPositive_exact : atanP q11EdgeS000G028082P06AtanMagnitude = q11EdgeS000G028082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082P06AtanMagnitude q11EdgeS000G028082P06AtanReduced q11EdgeS000G028082P06AtanShifted q11EdgeS000G028082P06AtanPositive
    q11EdgeS000G028082P06AtanReduced_exact q11EdgeS000G028082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P06AtanMagnitude = N3.frac (7029251148264247765569) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (7029251148264247765569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6778923130214247765568 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082P06AtanShifted.lo = N3.frac (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32a340b6c3a193e4
  have hBridge24 : q11EdgeS000G028082P06AtanShifted.hi = N3.frac (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a300f1cf06b099b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10011321550339233337024848316967394280373113555139786611570994189796553454910900150203083795780203968317143806884606784334326027381926147817752278157 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P06AtanShifted.hi) = N3.frac (8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10011321550083448562364064825971917954035515348285002168432697996430015590710986820794347387810110639164076734099627428819839947349891631360420563827 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P06AtanShifted.lo) = N3.frac (8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082P06AtanPositive.lo = N3.frac (8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa675eafe4665963
  have hBridge46 : q11EdgeS000G028082P06AtanPositive.hi = N3.frac (8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11600c945a8888f9
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P06AtanShifted.hi) = q11EdgeS000G028082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P06AtanShifted.lo) = q11EdgeS000G028082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082P06AtanValue_exact : atanI q11EdgeS000G028082P06AtanArgument = q11EdgeS000G028082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082P06AtanArgument q11EdgeS000G028082P06AtanMagnitude q11EdgeS000G028082P06AtanPositive q11EdgeS000G028082P06AtanValue
    q11EdgeS000G028082P06AtanMagnitude_exact q11EdgeS000G028082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P06AtanArgument = N3.frac (7029251148264247765569) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (7029251148264247765569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029251148264247765569 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P06AtanPositive.lo = N3.frac (8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa675eafe4665963
  have hBridge10 : q11EdgeS000G028082P06AtanPositive.hi = N3.frac (8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11600c945a8888f9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1687969194765 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4253303364789333113459136264076951531744868886020503603992142234715255607613241501978438873960352660243971736231907720846128695665435032005737017393967892858404864 rfl
  have hInt13 : (8235107599161736773819124304436546785175817392145186645789016979140655753292910613095460033214362263123828945672525668573406329609617593010042183354954330768481639 : Int) * 1099511627776 < ((1687969194765 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1110892018243804019665560361290524978968540665079030449446072076744280753132621167330001846120785791938584572986070235098903579132902553886819782606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G028082P06AtanPositive.lo) = N3.frac (1687969194765) 1099511627776 := root129_rdn_cert (1687969194765 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1687969194767 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4253303528740286163952233432973768546770549142204339128466114761536457568007351958952682873022723648077136232545423019319697603164396904040943323411404597911093247 rfl
  have hInt17 : (8235107599166615481248380269201815397598063155523618275076026260808936814829783869433045198385441073867852439571106778839585035228584117701444356492137241842475673 : Int) * 1099511627776 ≤ (1687969194767 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1110891854292850969172463192393707963942860408895194924972099549923078792738510710355757847058414804105420076672554936625334671633940681851613476588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G028082P06AtanPositive.hi) = N3.frac (1687969194767) 1099511627776 := root129_rup_cert (1687969194767 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082P06AtanValue.lo = N3.frac (1687969194765) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G028082P06AtanValue.hi = N3.frac (1687969194767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687969194765 : Int) * 1099511627776 = (1687969194765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082P06AtanPositive.lo) = q11EdgeS000G028082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687969194767 : Int) * 1099511627776 = (1687969194767 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082P06AtanPositive.hi) = q11EdgeS000G028082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082P06 : EV := ⟨⟨((-934004803545 : Rat) / 1099511627776), ((-934004803543 : Rat) / 1099511627776)⟩, ⟨((749422988819 : Rat) / 2199023255552), ((749422988821 : Rat) / 2199023255552)⟩, ⟨((1687969194765 : Rat) / 1099511627776), ((1687969194767 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G028082P06AtU_exact : edge q11EdgeS000G028082P06U q11EdgeS000G028082Y = q11EdgeS000G028082P06 := by
  refine q11Edge082_exact q11EdgeS000G028082P06U q11EdgeS000G028082Y q11EdgeS000G028082P06LogArgument q11EdgeS000G028082P06AtanArgument q11EdgeS000G028082P06LogValue q11EdgeS000G028082P06AtanValue q11EdgeS000G028082P06
    q11EdgeS000G028082P06LogArgument_exact q11EdgeS000G028082P06AtanArgument_exact q11EdgeS000G028082P06LogValue_exact q11EdgeS000G028082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P06U = N3.frac (7029251148264247765569) (5002389890224093405000) := rfl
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
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (7029251148264247765569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029251148264247765569 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082P06LogValue.lo = N3.frac (749422988819) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082P06LogValue.hi = N3.frac (749422988821) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749422988819 : Int) * (2199023255552 : Int) = (749422988819 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.lo) = N3.frac (749422988819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749422988821 : Int) * (2199023255552 : Int) = (749422988821 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.hi) = N3.frac (749422988821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082P06AtanValue.lo = N3.frac (1687969194765) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G028082P06AtanValue.hi = N3.frac (1687969194767) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749422988819 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449600266733 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449600266733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7029251148264247765569 : Int) * (-1449600266733 : Int) * (11000371701940997778290832834560000 : Int) = (-10189604339457100090936421653516077 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10189604339457100090936421653516077) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (1687969194765 : Int) * (8594040392141404514289713152 : Int) = (660228098523401383606640625 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082P06AtanValue.lo) = N3.frac (660228098523401383606640625) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10189604339457100090936421653516077 : Int) * 8594040392141404514289713152 + (660228098523401383606640625 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-9344512373347146319919921653516077 : Int) * 11000371701940997778290832834560000 * 8594040392141404514289713152 := rfl
  have hBridge57 : ((q11EdgeS000G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P06AtanValue.lo)) = N3.frac (-9344512373347146319919921653516077) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749422988821 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449600266731 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449600266731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7029251148264247765569 : Int) * (-1449600266731 : Int) * (11000371701940997778290832834560000 : Int) = (-10189604339443041588639893157984939 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189604339443041588639893157984939) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (1687969194767 : Int) * (8594040392141404514289713152 : Int) = (660228098524183658663046875 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082P06AtanValue.hi) = N3.frac (660228098524183658663046875) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189604339443041588639893157984939 : Int) * 8594040392141404514289713152 + (660228098524183658663046875 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-9344512373332086505551193157984939 : Int) * 11000371701940997778290832834560000 * 8594040392141404514289713152 := rfl
  have hBridge77 : ((q11EdgeS000G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P06AtanValue.hi)) = N3.frac (-9344512373332086505551193157984939) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-934004803545 : Int) * 11000371701940997778290832834560000 ≤ (-9344512373347146319919921653516077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1485037354209676289796990459445248 rfl
  have hInt80 : (-9344512373347146319919921653516077 : Int) * 1099511627776 < ((-934004803545 : Int)+1) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9515334347731321488493842375114751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P06AtanValue.lo))) = N3.frac (-934004803545) 1099511627776 := root129_rdn_cert (-934004803545 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-934004803543 : Int)-1) * 11000371701940997778290832834560000 < (-9344512373332086505551193157984939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7043106662833740504343241698574335 rfl
  have hInt84 : (-9344512373332086505551193157984939 : Int) * 1099511627776 ≤ (-934004803543 : Int) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3957265039107257273947591135985664 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P06AtanValue.hi))) = N3.frac (-934004803543) 1099511627776 := root129_rup_cert (-934004803543 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082P06.g.lo = N3.frac (-934004803545) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-934004803545 : Int) * 1099511627776 = (-934004803545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P06AtanValue.lo))) = q11EdgeS000G028082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082P06.g.hi = N3.frac (-934004803543) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-934004803543 : Int) * 1099511627776 = (-934004803543 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P06AtanValue.hi))) = q11EdgeS000G028082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082P06.l.lo = N3.frac (749422988819) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749422988819 : Int) * 2199023255552 = (749422988819 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.lo) = q11EdgeS000G028082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082P06.l.hi = N3.frac (749422988821) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749422988821 : Int) * 2199023255552 = (749422988821 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P06LogValue.hi) = q11EdgeS000G028082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082P06.a.lo = N3.frac (1687969194765) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687969194765 : Int) * 1099511627776 = (1687969194765 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G028082P06AtanValue.lo = q11EdgeS000G028082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082P06.a.hi = N3.frac (1687969194767) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687969194767 : Int) * 1099511627776 = (1687969194767 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G028082P06AtanValue.hi = q11EdgeS000G028082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082P06_exact : edge (q11EdgeS000G028082X - pinnedEdge 6) q11EdgeS000G028082Y = q11EdgeS000G028082P06 := by
  rw [q11EdgeS000G028082P06U_exact]
  exact q11EdgeS000G028082P06AtU_exact

end Li2Lean.P0.Q11Data
end
