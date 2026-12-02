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
def q11EdgeS000G028082F03U : Rat := ((29540005654272668088069 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082F03LogArgument : Rat := ((872674598171082042568324107770503203940148761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082F03AtanArgument : Rat := ((29540005654272668088069 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082F03U_exact : q11EdgeS000G028082X + frequencyEdge 3 = q11EdgeS000G028082F03U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 2 + (7 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (29540005654272668088069 : Int) * 5002389890224093405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G028082X + frequencyEdge 3) = N3.frac (29540005654272668088069) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082F03U = N3.frac (29540005654272668088069) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29540005654272668088069 : Int) * 5002389890224093405000 = (29540005654272668088069 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X + frequencyEdge 3) = q11EdgeS000G028082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082F03LogArgument_exact : q11EdgeS000G028082F03U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082F03LogArgument := by
  have hBridge1 : q11EdgeS000G028082F03U = N3.frac (29540005654272668088069) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29540005654272668088069 : Int) * (29540005654272668088069 : Int) * (25023904613816217267225568754164494025000000 : Int) = (872611934054461201442521607770503203940148761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082F03U * q11EdgeS000G028082F03U) = N3.frac (872611934054461201442521607770503203940148761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03U ^ 2) = (q11EdgeS000G028082F03U * q11EdgeS000G028082F03U) := pow_two q11EdgeS000G028082F03U
  have hBridge8 : (q11EdgeS000G028082F03U ^ 2) = N3.frac (872611934054461201442521607770503203940148761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((872611934054461201442521607770503203940148761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (872674598171082042568324107770503203940148761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082F03U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (872674598171082042568324107770503203940148761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082F03LogArgument = N3.frac (872674598171082042568324107770503203940148761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872674598171082042568324107770503203940148761 : Int) * 25023904613816217267225568754164494025000000 = (872674598171082042568324107770503203940148761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082F03U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082F03AtanArgument_exact : q11EdgeS000G028082F03U / q11EdgeS000G028082Y = q11EdgeS000G028082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G028082F03U = N3.frac (29540005654272668088069) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29540005654272668088069 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (29540005654272668088069 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082F03U / q11EdgeS000G028082Y) = N3.frac (29540005654272668088069) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082F03AtanArgument = N3.frac (29540005654272668088069) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29540005654272668088069 : Int) * 250328018050000000000 = (29540005654272668088069 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082F03U / q11EdgeS000G028082Y) = q11EdgeS000G028082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082F03LogK : Int := 5
def q11EdgeS000G028082F03LogDown : Rat := ((599124543837 : Rat) / 549755813888)
def q11EdgeS000G028082F03LogUp : Rat := ((1198249087675 : Rat) / 1099511627776)
def q11EdgeS000G028082F03LogY : Rat := ((49368729949 : Rat) / 1148880357725)
theorem q11EdgeS000G028082F03LogK_exact : logRed q11EdgeS000G028082F03LogArgument = q11EdgeS000G028082F03LogK := by
  have hBridge1 : q11EdgeS000G028082F03LogArgument = N3.frac (872674598171082042568324107770503203940148761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4391900978067817926162741595019951968172841 : Int) * 872674598171082042568324107770503203940148761 + (-153161566126111339992482094710960772846951476 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082F03LogArgument.num = (872674598171082042568324107770503203940148761 : Int) ∧ q11EdgeS000G028082F03LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (4391900978067817926162741595019951968172841) (-153161566126111339992482094710960772846951476) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872674598171082042568324107770503203940148761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872674598171082042568324107770503203940148761 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872674598171082042568324107770503203940148761 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800764947642118952551218200133263808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872674598171082042568324107770503203940148761 : Int) * 1 * (800764947642118952551218200133263808800000000 : Int) = (872674598171082042568324107770503203940148761 : Int) * 25023904613816217267225568754164494025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082F03LogArgument / pow2z (5 : Int)) = N3.frac (872674598171082042568324107770503203940148761) (800764947642118952551218200133263808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800764947642118952551218200133263808800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800764947642118952551218200133263808799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872674598171082042568324107770503203940148761 : Int) * 3 ≤ (4 : Int) * 800764947642118952551218200133263808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585035996055229682499900477221545623379553717 rfl
  have hBridge42 : (q11EdgeS000G028082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800764947642118952551218200133263808800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800764947642118952551218200133263808799999999 rfl
  have hInt45 : (2 : Int) * 800764947642118952551218200133263808800000000 ≤ (872674598171082042568324107770503203940148761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016493899229008222602535923044981994220446283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G028082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G028082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872674598171082042568324107770503203940148761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G028082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G028082F03LogDown_exact : rdn (q11EdgeS000G028082F03LogArgument / pow2z q11EdgeS000G028082F03LogK) = q11EdgeS000G028082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F03LogArgument = N3.frac (872674598171082042568324107770503203940148761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800764947642118952551218200133263808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872674598171082042568324107770503203940148761 : Int) * 1 * (800764947642118952551218200133263808800000000 : Int) = (872674598171082042568324107770503203940148761 : Int) * 25023904613816217267225568754164494025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F03LogArgument / pow2z q11EdgeS000G028082F03LogK) = N3.frac (872674598171082042568324107770503203940148761) (800764947642118952551218200133263808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800764947642118952551218200133263808800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198249087674 : Int) * 800764947642118952551218200133263808800000000 ≤ (872674598171082042568324107770503203940148761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365716804859260364101123888293888355499585536 rfl
  have hInt18 : (872674598171082042568324107770503203940148761 : Int) * 1099511627776 < ((1198249087674 : Int)+1) * 800764947642118952551218200133263808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435048142782858588450094311839375453300414463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082F03LogArgument / pow2z q11EdgeS000G028082F03LogK)) = N3.frac (1198249087674) 1099511627776 := root129_rdn_cert (1198249087674 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F03LogDown = N3.frac (599124543837) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198249087674 : Int) * 549755813888 = (599124543837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082F03LogArgument / pow2z q11EdgeS000G028082F03LogK)) = q11EdgeS000G028082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F03LogUp_exact : rup (q11EdgeS000G028082F03LogArgument / pow2z q11EdgeS000G028082F03LogK) = q11EdgeS000G028082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F03LogArgument = N3.frac (872674598171082042568324107770503203940148761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800764947642118952551218200133263808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872674598171082042568324107770503203940148761 : Int) * 1 * (800764947642118952551218200133263808800000000 : Int) = (872674598171082042568324107770503203940148761 : Int) * 25023904613816217267225568754164494025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F03LogArgument / pow2z q11EdgeS000G028082F03LogK) = N3.frac (872674598171082042568324107770503203940148761) (800764947642118952551218200133263808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800764947642118952551218200133263808800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198249087675 : Int)-1) * 800764947642118952551218200133263808800000000 < (872674598171082042568324107770503203940148761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365716804859260364101123888293888355499585535 rfl
  have hInt18 : (872674598171082042568324107770503203940148761 : Int) * 1099511627776 ≤ (1198249087675 : Int) * 800764947642118952551218200133263808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435048142782858588450094311839375453300414464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082F03LogArgument / pow2z q11EdgeS000G028082F03LogK)) = N3.frac (1198249087675) 1099511627776 := root129_rup_cert (1198249087675 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F03LogUp = N3.frac (1198249087675) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198249087675 : Int) * 1099511627776 = (1198249087675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082F03LogArgument / pow2z q11EdgeS000G028082F03LogK)) = q11EdgeS000G028082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F03LogY_exact : logCoordinate q11EdgeS000G028082F03LogDown = q11EdgeS000G028082F03LogY := by
  have hBridge1 : q11EdgeS000G028082F03LogDown = N3.frac (599124543837) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599124543837 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49368729949 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082F03LogDown - (1 : Rat)) = N3.frac (49368729949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599124543837 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148880357725 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082F03LogDown + (1 : Rat)) = N3.frac (1148880357725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49368729949 : Int) * 549755813888 * (1148880357725 : Int) = (49368729949 : Int) * 549755813888 * (1148880357725 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082F03LogDown - (1 : Rat)) / (q11EdgeS000G028082F03LogDown + (1 : Rat))) = N3.frac (49368729949) (1148880357725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082F03LogDown = ((q11EdgeS000G028082F03LogDown - (1 : Rat)) / (q11EdgeS000G028082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082F03LogDown = N3.frac (49368729949) (1148880357725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt23 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49368729949 : Int) * 1148880357725 = (49368729949 : Int) * 1148880357725 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082F03LogDown = q11EdgeS000G028082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082F03LogH0 : Rat := ((36079298022091979894782233605120699968150411950457036680532627789809890341244388141564591584970861176194045252018684954444 : Rat) / 36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625)
def q11EdgeS000G028082F03LogH1 : Rat := ((9115934981216410043192003094732106045928724503125762232146107206950899994983576343973507858564419 : Rat) / 27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625)
def q11EdgeS000G028082F03LogH2 : Rat := ((4144714180737268352802673833556929510559275028310735327874504260627458144 : Rat) / 20696234472196838903795622822204439719661855806189470383166936222900390625)
def q11EdgeS000G028082F03LogH3 : Rat := ((15702396772747017552457740635987879557098861574333 : Rat) / 109758905365523330020352488828704168093694430859375)
def q11EdgeS000G028082F03LogH4 : Rat := ((1321920207590959931346844 : Rat) / 11879334687296915704580625)
def q11EdgeS000G028082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F03LogP1 : Rat := ((2437271496777289542601 : Rat) / 1319926076366323967175625)
def q11EdgeS000G028082F03LogP2 : Rat := ((5940292349003009309244769035228871793845201 : Rat) / 1742204847071798889211944267122288382439594140625)
def q11EdgeS000G028082F03LogP3 : Rat := ((14478105224749245730517693821022160543522234445677902652288907801 : Rat) / 2299581608021870989310624758022715524406872867354385598129659580322265625)
def q11EdgeS000G028082F03LogP4 : Rat := ((35287073191623690154364961992426487814142288583839299697241017874319990186345150730401 : Rat) / 3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625)
def q11EdgeS000G028082F03LogP5 : Rat := ((86004177694638438952414749189866535015514279992769291189150756009263251029364614768884968917043794355313001 : Rat) / 4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625)
def q11EdgeS000G028082F03LogP6 : Rat := ((209615530898911407226697207433845919839836366713785524653804570003962004206236619078837026277717995382203146723046244221478655601 : Rat) / 5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625)
theorem q11EdgeS000G028082F03LogH6_exact : hsum (q11EdgeS000G028082F03LogY ^ 2) 6 0 = q11EdgeS000G028082F03LogH6 := by
  have hBridge1 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt2 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge6 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge8 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082F03LogH5_exact : hsum (q11EdgeS000G028082F03LogY ^ 2) 5 1 = q11EdgeS000G028082F03LogH5 := by
  have hBridge1 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt2 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge6 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge8 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2437271496777289542601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1319926076366323967175625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH6)) = q11EdgeS000G028082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 5 0 q11EdgeS000G028082F03LogH6 q11EdgeS000G028082F03LogH5 q11EdgeS000G028082F03LogH6_exact hBridge32
theorem q11EdgeS000G028082F03LogH4_exact : hsum (q11EdgeS000G028082F03LogY ^ 2) 4 2 = q11EdgeS000G028082F03LogH4 := by
  have hBridge1 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt2 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge6 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge8 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F03LogH4 = N3.frac (1321920207590959931346844) (11879334687296915704580625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2437271496777289542601 : Int) * (1 : Int) * (1319926076366323967175625 : Int) = (221570136070662685691 : Int) * 1319926076366323967175625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH5) = N3.frac (221570136070662685691) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11879334687296915704580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1319926076366323967175625 + (221570136070662685691 : Int) * 9) * (11879334687296915704580625 : Int) = (1321920207590959931346844 : Int) * 9 * 1319926076366323967175625 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH5)) = N3.frac (1321920207590959931346844) (11879334687296915704580625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11879334687296915704580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11879334687296915704580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1321920207590959931346844 : Int) * 11879334687296915704580625 = (1321920207590959931346844 : Int) * 11879334687296915704580625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH5)) = q11EdgeS000G028082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 4 1 q11EdgeS000G028082F03LogH5 q11EdgeS000G028082F03LogH4 q11EdgeS000G028082F03LogH5_exact hBridge32
theorem q11EdgeS000G028082F03LogH3_exact : hsum (q11EdgeS000G028082F03LogY ^ 2) 3 3 = q11EdgeS000G028082F03LogH3 := by
  have hBridge1 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt2 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge6 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge8 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F03LogH3 = N3.frac (15702396772747017552457740635987879557098861574333) (109758905365523330020352488828704168093694430859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F03LogH4 = N3.frac (1321920207590959931346844) (11879334687296915704580625) := rfl
  have hInt19 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11879334687296915704580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15679843623646190002907498404100595441956347265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2437271496777289542601 : Int) * (1321920207590959931346844 : Int) * (15679843623646190002907498404100595441956347265625 : Int) = (3221878442975364221463175983897730734644901244 : Int) * 1319926076366323967175625 * 11879334687296915704580625 := rfl
  have hBridge23 : ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH4) = N3.frac (3221878442975364221463175983897730734644901244) (15679843623646190002907498404100595441956347265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15679843623646190002907498404100595441956347265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109758905365523330020352488828704168093694430859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15679843623646190002907498404100595441956347265625 + (3221878442975364221463175983897730734644901244 : Int) * 7) * (109758905365523330020352488828704168093694430859375 : Int) = (15702396772747017552457740635987879557098861574333 : Int) * 7 * 15679843623646190002907498404100595441956347265625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH4)) = N3.frac (15702396772747017552457740635987879557098861574333) (109758905365523330020352488828704168093694430859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109758905365523330020352488828704168093694430859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109758905365523330020352488828704168093694430859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15702396772747017552457740635987879557098861574333 : Int) * 109758905365523330020352488828704168093694430859375 = (15702396772747017552457740635987879557098861574333 : Int) * 109758905365523330020352488828704168093694430859375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH4)) = q11EdgeS000G028082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 3 2 q11EdgeS000G028082F03LogH4 q11EdgeS000G028082F03LogH3 q11EdgeS000G028082F03LogH4_exact hBridge32
theorem q11EdgeS000G028082F03LogH2_exact : hsum (q11EdgeS000G028082F03LogY ^ 2) 2 4 = q11EdgeS000G028082F03LogH2 := by
  have hBridge1 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt2 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge6 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge8 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F03LogH2 = N3.frac (4144714180737268352802673833556929510559275028310735327874504260627458144) (20696234472196838903795622822204439719661855806189470383166936222900390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F03LogH3 = N3.frac (15702396772747017552457740635987879557098861574333) (109758905365523330020352488828704168093694430859375) := rfl
  have hInt19 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109758905365523330020352488828704168093694430859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20696234472196838903795622822204439719661855806189470383166936222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2437271496777289542601 : Int) * (15702396772747017552457740635987879557098861574333 : Int) * (20696234472196838903795622822204439719661855806189470383166936222900390625 : Int) = (5467286297900572043549269116041566626903867072841251241117016047380019 : Int) * 1319926076366323967175625 * 109758905365523330020352488828704168093694430859375 := rfl
  have hBridge23 : ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH3) = N3.frac (5467286297900572043549269116041566626903867072841251241117016047380019) (20696234472196838903795622822204439719661855806189470383166936222900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20696234472196838903795622822204439719661855806189470383166936222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20696234472196838903795622822204439719661855806189470383166936222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20696234472196838903795622822204439719661855806189470383166936222900390625 + (5467286297900572043549269116041566626903867072841251241117016047380019 : Int) * 5) * (20696234472196838903795622822204439719661855806189470383166936222900390625 : Int) = (4144714180737268352802673833556929510559275028310735327874504260627458144 : Int) * 5 * 20696234472196838903795622822204439719661855806189470383166936222900390625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH3)) = N3.frac (4144714180737268352802673833556929510559275028310735327874504260627458144) (20696234472196838903795622822204439719661855806189470383166936222900390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20696234472196838903795622822204439719661855806189470383166936222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20696234472196838903795622822204439719661855806189470383166936222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4144714180737268352802673833556929510559275028310735327874504260627458144 : Int) * 20696234472196838903795622822204439719661855806189470383166936222900390625 = (4144714180737268352802673833556929510559275028310735327874504260627458144 : Int) * 20696234472196838903795622822204439719661855806189470383166936222900390625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH3)) = q11EdgeS000G028082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 2 3 q11EdgeS000G028082F03LogH3 q11EdgeS000G028082F03LogH2 q11EdgeS000G028082F03LogH3_exact hBridge32
theorem q11EdgeS000G028082F03LogH1_exact : hsum (q11EdgeS000G028082F03LogY ^ 2) 1 5 = q11EdgeS000G028082F03LogH1 := by
  have hBridge1 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt2 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge6 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge8 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F03LogH1 = N3.frac (9115934981216410043192003094732106045928724503125762232146107206950899994983576343973507858564419) (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F03LogH2 = N3.frac (4144714180737268352802673833556929510559275028310735327874504260627458144) (20696234472196838903795622822204439719661855806189470383166936222900390625) := rfl
  have hInt19 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20696234472196838903795622822204439719661855806189470383166936222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2437271496777289542601 : Int) * (4144714180737268352802673833556929510559275028310735327874504260627458144 : Int) * (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 : Int) = (10101793734999579410945978410017535629862608989082965931882556288259403991577006058011032392544 : Int) * 1319926076366323967175625 * 20696234472196838903795622822204439719661855806189470383166936222900390625 := rfl
  have hBridge23 : ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH2) = N3.frac (10101793734999579410945978410017535629862608989082965931882556288259403991577006058011032392544) (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 + (10101793734999579410945978410017535629862608989082965931882556288259403991577006058011032392544 : Int) * 3) * (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 : Int) = (9115934981216410043192003094732106045928724503125762232146107206950899994983576343973507858564419 : Int) * 3 * 27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH2)) = N3.frac (9115934981216410043192003094732106045928724503125762232146107206950899994983576343973507858564419) (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9115934981216410043192003094732106045928724503125762232146107206950899994983576343973507858564419 : Int) * 27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 = (9115934981216410043192003094732106045928724503125762232146107206950899994983576343973507858564419 : Int) * 27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH2)) = q11EdgeS000G028082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 1 4 q11EdgeS000G028082F03LogH2 q11EdgeS000G028082F03LogH1 q11EdgeS000G028082F03LogH2_exact hBridge32
theorem q11EdgeS000G028082F03LogH0_exact : hsum (q11EdgeS000G028082F03LogY ^ 2) 0 6 = q11EdgeS000G028082F03LogH0 := by
  have hBridge1 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt2 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge6 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge8 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F03LogH0 = N3.frac (36079298022091979894782233605120699968150411950457036680532627789809890341244388141564591584970861176194045252018684954444) (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F03LogH1 = N3.frac (9115934981216410043192003094732106045928724503125762232146107206950899994983576343973507858564419) (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625) := rfl
  have hInt19 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2437271496777289542601 : Int) * (9115934981216410043192003094732106045928724503125762232146107206950899994983576343973507858564419 : Int) * (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 : Int) = (22218008496193772537650156887002324561316642260174548158965006723065930078813588316272599333725389674745840245003313819 : Int) * 1319926076366323967175625 * 27317499562444231391343171348966265530896585682410037798642673951987921772975998013746490478515625 := rfl
  have hBridge23 : ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH1) = N3.frac (22218008496193772537650156887002324561316642260174548158965006723065930078813588316272599333725389674745840245003313819) (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 + (22218008496193772537650156887002324561316642260174548158965006723065930078813588316272599333725389674745840245003313819 : Int) * 1) * (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 : Int) = (36079298022091979894782233605120699968150411950457036680532627789809890341244388141564591584970861176194045252018684954444 : Int) * 1 * 36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH1)) = N3.frac (36079298022091979894782233605120699968150411950457036680532627789809890341244388141564591584970861176194045252018684954444) (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36079298022091979894782233605120699968150411950457036680532627789809890341244388141564591584970861176194045252018684954444 : Int) * 36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 = (36079298022091979894782233605120699968150411950457036680532627789809890341244388141564591584970861176194045252018684954444 : Int) * 36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F03LogY ^ 2) * q11EdgeS000G028082F03LogH1)) = q11EdgeS000G028082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 0 5 q11EdgeS000G028082F03LogH1 q11EdgeS000G028082F03LogH0 q11EdgeS000G028082F03LogH1_exact hBridge32
theorem q11EdgeS000G028082F03LogP0_exact : (q11EdgeS000G028082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F03LogP0 := by
  have hBridge1 : q11EdgeS000G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082F03LogP1_exact : (q11EdgeS000G028082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F03LogP1 := by
  have hBridge1 : q11EdgeS000G028082F03LogP1 = N3.frac (2437271496777289542601) (1319926076366323967175625) := rfl
  have hBridge2 : q11EdgeS000G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt4 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge8 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge10 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2437271496777289542601 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1 * 1319926076366323967175625 := rfl
  have hBridge15 : (q11EdgeS000G028082F03LogP0 * (q11EdgeS000G028082F03LogY ^ 2)) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2437271496777289542601 : Int) * 1319926076366323967175625 = (2437271496777289542601 : Int) * 1319926076366323967175625 := rfl
  have hBridge19 : (q11EdgeS000G028082F03LogP0 * (q11EdgeS000G028082F03LogY ^ 2)) = q11EdgeS000G028082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 0 q11EdgeS000G028082F03LogP0 q11EdgeS000G028082F03LogP1 q11EdgeS000G028082F03LogP0_exact hBridge19
theorem q11EdgeS000G028082F03LogP2_exact : (q11EdgeS000G028082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F03LogP2 := by
  have hBridge1 : q11EdgeS000G028082F03LogP2 = N3.frac (5940292349003009309244769035228871793845201) (1742204847071798889211944267122288382439594140625) := rfl
  have hBridge2 : q11EdgeS000G028082F03LogP1 = N3.frac (2437271496777289542601) (1319926076366323967175625) := rfl
  have hBridge3 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt4 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge8 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge10 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge9.trans hBridge8
  have hInt11 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1742204847071798889211944267122288382439594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2437271496777289542601 : Int) * (2437271496777289542601 : Int) * (1742204847071798889211944267122288382439594140625 : Int) = (5940292349003009309244769035228871793845201 : Int) * 1319926076366323967175625 * 1319926076366323967175625 := rfl
  have hBridge15 : (q11EdgeS000G028082F03LogP1 * (q11EdgeS000G028082F03LogY ^ 2)) = N3.frac (5940292349003009309244769035228871793845201) (1742204847071798889211944267122288382439594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1742204847071798889211944267122288382439594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1742204847071798889211944267122288382439594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5940292349003009309244769035228871793845201 : Int) * 1742204847071798889211944267122288382439594140625 = (5940292349003009309244769035228871793845201 : Int) * 1742204847071798889211944267122288382439594140625 := rfl
  have hBridge19 : (q11EdgeS000G028082F03LogP1 * (q11EdgeS000G028082F03LogY ^ 2)) = q11EdgeS000G028082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 1 q11EdgeS000G028082F03LogP1 q11EdgeS000G028082F03LogP2 q11EdgeS000G028082F03LogP1_exact hBridge19
theorem q11EdgeS000G028082F03LogP3_exact : (q11EdgeS000G028082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F03LogP3 := by
  have hBridge1 : q11EdgeS000G028082F03LogP3 = N3.frac (14478105224749245730517693821022160543522234445677902652288907801) (2299581608021870989310624758022715524406872867354385598129659580322265625) := rfl
  have hBridge2 : q11EdgeS000G028082F03LogP2 = N3.frac (5940292349003009309244769035228871793845201) (1742204847071798889211944267122288382439594140625) := rfl
  have hBridge3 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt4 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge8 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge10 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge9.trans hBridge8
  have hInt11 : (1742204847071798889211944267122288382439594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2299581608021870989310624758022715524406872867354385598129659580322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5940292349003009309244769035228871793845201 : Int) * (2437271496777289542601 : Int) * (2299581608021870989310624758022715524406872867354385598129659580322265625 : Int) = (14478105224749245730517693821022160543522234445677902652288907801 : Int) * 1742204847071798889211944267122288382439594140625 * 1319926076366323967175625 := rfl
  have hBridge15 : (q11EdgeS000G028082F03LogP2 * (q11EdgeS000G028082F03LogY ^ 2)) = N3.frac (14478105224749245730517693821022160543522234445677902652288907801) (2299581608021870989310624758022715524406872867354385598129659580322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2299581608021870989310624758022715524406872867354385598129659580322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2299581608021870989310624758022715524406872867354385598129659580322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14478105224749245730517693821022160543522234445677902652288907801 : Int) * 2299581608021870989310624758022715524406872867354385598129659580322265625 = (14478105224749245730517693821022160543522234445677902652288907801 : Int) * 2299581608021870989310624758022715524406872867354385598129659580322265625 := rfl
  have hBridge19 : (q11EdgeS000G028082F03LogP2 * (q11EdgeS000G028082F03LogY ^ 2)) = q11EdgeS000G028082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 2 q11EdgeS000G028082F03LogP2 q11EdgeS000G028082F03LogP3 q11EdgeS000G028082F03LogP2_exact hBridge19
theorem q11EdgeS000G028082F03LogP4_exact : (q11EdgeS000G028082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F03LogP4 := by
  have hBridge1 : q11EdgeS000G028082F03LogP4 = N3.frac (35287073191623690154364961992426487814142288583839299697241017874319990186345150730401) (3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625) := rfl
  have hBridge2 : q11EdgeS000G028082F03LogP3 = N3.frac (14478105224749245730517693821022160543522234445677902652288907801) (2299581608021870989310624758022715524406872867354385598129659580322265625) := rfl
  have hBridge3 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt4 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge8 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge10 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge9.trans hBridge8
  have hInt11 : (2299581608021870989310624758022715524406872867354385598129659580322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14478105224749245730517693821022160543522234445677902652288907801 : Int) * (2437271496777289542601 : Int) * (3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625 : Int) = (35287073191623690154364961992426487814142288583839299697241017874319990186345150730401 : Int) * 2299581608021870989310624758022715524406872867354385598129659580322265625 * 1319926076366323967175625 := rfl
  have hBridge15 : (q11EdgeS000G028082F03LogP3 * (q11EdgeS000G028082F03LogY ^ 2)) = N3.frac (35287073191623690154364961992426487814142288583839299697241017874319990186345150730401) (3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35287073191623690154364961992426487814142288583839299697241017874319990186345150730401 : Int) * 3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625 = (35287073191623690154364961992426487814142288583839299697241017874319990186345150730401 : Int) * 3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625 := rfl
  have hBridge19 : (q11EdgeS000G028082F03LogP3 * (q11EdgeS000G028082F03LogY ^ 2)) = q11EdgeS000G028082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 3 q11EdgeS000G028082F03LogP3 q11EdgeS000G028082F03LogP4 q11EdgeS000G028082F03LogP3_exact hBridge19
theorem q11EdgeS000G028082F03LogP5_exact : (q11EdgeS000G028082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F03LogP5 := by
  have hBridge1 : q11EdgeS000G028082F03LogP5 = N3.frac (86004177694638438952414749189866535015514279992769291189150756009263251029364614768884968917043794355313001) (4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625) := rfl
  have hBridge2 : q11EdgeS000G028082F03LogP4 = N3.frac (35287073191623690154364961992426487814142288583839299697241017874319990186345150730401) (3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625) := rfl
  have hBridge3 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt4 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge8 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge10 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge9.trans hBridge8
  have hInt11 : (3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35287073191623690154364961992426487814142288583839299697241017874319990186345150730401 : Int) * (2437271496777289542601 : Int) * (4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625 : Int) = (86004177694638438952414749189866535015514279992769291189150756009263251029364614768884968917043794355313001 : Int) * 3035277729160470154593685705440696170099620631378893088738074883554213530330666445971832275390625 * 1319926076366323967175625 := rfl
  have hBridge15 : (q11EdgeS000G028082F03LogP4 * (q11EdgeS000G028082F03LogY ^ 2)) = N3.frac (86004177694638438952414749189866535015514279992769291189150756009263251029364614768884968917043794355313001) (4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86004177694638438952414749189866535015514279992769291189150756009263251029364614768884968917043794355313001 : Int) * 4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625 = (86004177694638438952414749189866535015514279992769291189150756009263251029364614768884968917043794355313001 : Int) * 4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625 := rfl
  have hBridge19 : (q11EdgeS000G028082F03LogP4 * (q11EdgeS000G028082F03LogY ^ 2)) = q11EdgeS000G028082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 4 q11EdgeS000G028082F03LogP4 q11EdgeS000G028082F03LogP5 q11EdgeS000G028082F03LogP4_exact hBridge19
theorem q11EdgeS000G028082F03LogP6_exact : (q11EdgeS000G028082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F03LogP6 := by
  have hBridge1 : q11EdgeS000G028082F03LogP6 = N3.frac (209615530898911407226697207433845919839836366713785524653804570003962004206236619078837026277717995382203146723046244221478655601) (5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625) := rfl
  have hBridge2 : q11EdgeS000G028082F03LogP5 = N3.frac (86004177694638438952414749189866535015514279992769291189150756009263251029364614768884968917043794355313001) (4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625) := rfl
  have hBridge3 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hInt4 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge8 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge10 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge9.trans hBridge8
  have hInt11 : (4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86004177694638438952414749189866535015514279992769291189150756009263251029364614768884968917043794355313001 : Int) * (2437271496777289542601 : Int) * (5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625 : Int) = (209615530898911407226697207433845919839836366713785524653804570003962004206236619078837026277717995382203146723046244221478655601 : Int) * 4006342223732865124693842605359299738176566145355206903597073642565202712351730505916479887293015087391033267974853515625 * 1319926076366323967175625 := rfl
  have hBridge15 : (q11EdgeS000G028082F03LogP5 * (q11EdgeS000G028082F03LogY ^ 2)) = N3.frac (209615530898911407226697207433845919839836366713785524653804570003962004206236619078837026277717995382203146723046244221478655601) (5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209615530898911407226697207433845919839836366713785524653804570003962004206236619078837026277717995382203146723046244221478655601 : Int) * 5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625 = (209615530898911407226697207433845919839836366713785524653804570003962004206236619078837026277717995382203146723046244221478655601 : Int) * 5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625 := rfl
  have hBridge19 : (q11EdgeS000G028082F03LogP5 * (q11EdgeS000G028082F03LogY ^ 2)) = q11EdgeS000G028082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03LogY ^ 2) 5 q11EdgeS000G028082F03LogP5 q11EdgeS000G028082F03LogP6 q11EdgeS000G028082F03LogP5_exact hBridge19
def q11EdgeS000G028082F03LogPositive : QI := ⟨((244073109159 : Rat) / 68719476736), ((3905169746545 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082F03LogPositive_exact : logPos q11EdgeS000G028082F03LogArgument q11EdgeS000G028082F03LogK = q11EdgeS000G028082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082F03LogArgument q11EdgeS000G028082F03LogK q11EdgeS000G028082F03LogDown q11EdgeS000G028082F03LogUp q11EdgeS000G028082F03LogY q11EdgeS000G028082F03LogH0 q11EdgeS000G028082F03LogP6 q11EdgeS000G028082F03LogPositive
    q11EdgeS000G028082F03LogDown_exact q11EdgeS000G028082F03LogUp_exact q11EdgeS000G028082F03LogY_exact q11EdgeS000G028082F03LogH0_exact q11EdgeS000G028082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F03LogDown = N3.frac (599124543837) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G028082F03LogUp = N3.frac (1198249087675) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082F03LogY = N3.frac (49368729949) (1148880357725) := rfl
  have hBridge7 : q11EdgeS000G028082F03LogH0 = N3.frac (36079298022091979894782233605120699968150411950457036680532627789809890341244388141564591584970861176194045252018684954444) (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625) := rfl
  have hBridge8 : q11EdgeS000G028082F03LogP6 = N3.frac (209615530898911407226697207433845919839836366713785524653804570003962004206236619078837026277717995382203146723046244221478655601) (5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599124543837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599124543836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148880357725 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148880357724 rfl
  have hInt15 : (0 : Int) * 1148880357725 ≤ (49368729949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49368729949 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G028082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49368729949 : Int) * (36079298022091979894782233605120699968150411950457036680532627789809890341244388141564591584970861176194045252018684954444 : Int) * (41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 : Int) = (1781189120802148791464241525014236540277470588595215811008002686838457210306197654772640304298904332441492327668796104618055203443356 : Int) * 1148880357725 * 36057080013595786122244583448233697643589095308196862132373662783086824411165574553248318985637135786519299411773681640625 := rfl
  have hBridge21 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0) = N3.frac (1781189120802148791464241525014236540277470588595215811008002686838457210306197654772640304298904332441492327668796104618055203443356) (41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1781189120802148791464241525014236540277470588595215811008002686838457210306197654772640304298904332441492327668796104618055203443356 : Int) * (41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 : Int) = (3562378241604297582928483050028473080554941177190431622016005373676914420612395309545280608597808664882984655337592209236110406886712 : Int) * 1 * 41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) = N3.frac (3562378241604297582928483050028473080554941177190431622016005373676914420612395309545280608597808664882984655337592209236110406886712) (41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6075366154781569228874164398624422271572391601089771321321421392705823966207453879174643439731354402477471586720751427919612632792844215376675128936767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49368729949 : Int) * (209615530898911407226697207433845919839836366713785524653804570003962004206236619078837026277717995382203146723046244221478655601 : Int) * (6075366154781569228874164398624422271572391601089771321321421392705823966207453879174643439731354402477471586720751427919612632792844215376675128936767578125 : Int) = (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349 : Int) * 1148880357725 * 5288075571952453913535432925250399594712412595390271947754673144423589389038837550707193625966606219599315577393275629230283551275730133056640625 := rfl
  have hBridge31 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) = N3.frac (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349) (6075366154781569228874164398624422271572391601089771321321421392705823966207453879174643439731354402477471586720751427919612632792844215376675128936767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148880357725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49368729949 : Int) * (49368729949 : Int) * (1319926076366323967175625 : Int) = (2437271496777289542601 : Int) * 1148880357725 * 1148880357725 := rfl
  have hBridge36 : (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) = N3.frac (2437271496777289542601) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G028082F03LogY ^ 2) = (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogY) := pow_two q11EdgeS000G028082F03LogY
  have hBridge38 : (q11EdgeS000G028082F03LogY ^ 2) = N3.frac (2437271496777289542601) (1319926076366323967175625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1319926076366323967175625 - (2437271496777289542601 : Int) * 1) * (1319926076366323967175625 : Int) = (1317488804869546677633024 : Int) * 1 * 1319926076366323967175625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2)) = N3.frac (1317488804869546677633024) (1319926076366323967175625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6075366154781569228874164398624422271572391601089771321321421392705823966207453879174643439731354402477471586720751427919612632792844215376675128936767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1319926076366323967175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6064147862313025686011953259743751939972674883458826607122670369908973201095465042983651076449904575160559309128333120792671445754839040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317488804869546677633024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349 : Int) * 1319926076366323967175625 * (6064147862313025686011953259743751939972674883458826607122670369908973201095465042983651076449904575160559309128333120792671445754839040000000000000000000000 : Int) = (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349 : Int) * 6075366154781569228874164398624422271572391601089771321321421392705823966207453879174643439731354402477471586720751427919612632792844215376675128936767578125 * (1317488804869546677633024 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))) = N3.frac (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349) (6064147862313025686011953259743751939972674883458826607122670369908973201095465042983651076449904575160559309128333120792671445754839040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6064147862313025686011953259743751939972674883458826607122670369908973201095465042983651076449904575160559309128333120792671445754839040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3032073931156512843005976629871875969986337441729413303561335184954486600547732521491825538224952287580279654564166560396335722877419520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349 : Int) * (3032073931156512843005976629871875969986337441729413303561335184954486600547732521491825538224952287580279654564166560396335722877419520000000000000000000000 : Int) = (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349 : Int) * 1 * 6064147862313025686011953259743751939972674883458826607122670369908973201095465042983651076449904575160559309128333120792671445754839040000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2)))) = N3.frac (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349) (3032073931156512843005976629871875969986337441729413303561335184954486600547732521491825538224952287580279654564166560396335722877419520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G028082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G028082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G028082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G028082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198249087675 : Int) * 549755813888 - (599124543837 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G028082F03LogUp - q11EdgeS000G028082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198249087674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599124543837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198249087674 : Int) = (1 : Int) * 1099511627776 * (599124543837 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G028082F03LogUp - q11EdgeS000G028082F03LogDown) / q11EdgeS000G028082F03LogDown) = N3.frac (1) (1198249087674) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3032073931156512843005976629871875969986337441729413303561335184954486600547732521491825538224952287580279654564166560396335722877419520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3562378241604297582928483050028473080554941177190431622016005373676914420612395309545280608597808664882984655337592209236110406886712 : Int) * 3032073931156512843005976629871875969986337441729413303561335184954486600547732521491825538224952287580279654564166560396335722877419520000000000000000000000 - (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349 : Int) * 41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125) * (9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000 : Int) = (782232242004087173663263883686832289446410409796193235827395585655486967418611676768896071770697606237320146059187781521131584776367029797586500044143779801 : Int) * 41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 * 3032073931156512843005976629871875969986337441729413303561335184954486600547732521491825538224952287580279654564166560396335722877419520000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))))) = N3.frac (782232242004087173663263883686832289446410409796193235827395585655486967418611676768896071770697606237320146059187781521131584776367029797586500044143779801) (9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G028082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((782232242004087173663263883686832289446410409796193235827395585655486967418611676768896071770697606237320146059187781521131584776367029797586500044143779801 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000) * (9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000 : Int) = (32307334691460786043463692353786490063941504079947251413173975290733118872835154305855328571227223664362920182935105348391260228590301786765996080377878077401 : Int) * 9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))))) + ((q11EdgeS000G028082F03LogK : Rat) * L2.lo)) = N3.frac (32307334691460786043463692353786490063941504079947251413173975290733118872835154305855328571227223664362920182935105348391260228590301786765996080377878077401) (9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3032073931156512843005976629871875969986337441729413303561335184954486600547732521491825538224952287580279654564166560396335722877419520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3562378241604297582928483050028473080554941177190431622016005373676914420612395309545280608597808664882984655337592209236110406886712 : Int) * 3032073931156512843005976629871875969986337441729413303561335184954486600547732521491825538224952287580279654564166560396335722877419520000000000000000000000 + (10348452538064622481450381456993974499048382920642210142138959531947666045714497748897886291286876390001616191228094325608881493833345294349 : Int) * 41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125) * (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 : Int) = (156446448400817447150795822414913435629739830352008046023538621901749564050473773690978469211536819924927578756089224306165746428986596690175092608843109179 : Int) * 41425270984538874623676947611950344568166129370590330091363960001601309909234167776941085776973701699460691940814929440021514892578125 * 3032073931156512843005976629871875969986337441729413303561335184954486600547732521491825538224952287580279654564166560396335722877419520000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))))) = N3.frac (156446448400817447150795822414913435629739830352008046023538621901749564050473773690978469211536819924927578756089224306165746428986596690175092608843109179) (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198249087674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((156446448400817447150795822414913435629739830352008046023538621901749564050473773690978469211536819924927578756089224306165746428986596690175092608843109179 : Int) * 1198249087674 + (1 : Int) * 1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000) * (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 : Int) = (156446448402335699388504897087121109633045916996882326713386861107776255465854507418474332499069525941617351971246500404071503353005284690175092608843109179 : Int) * 1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 * 1198249087674 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))))) + ((q11EdgeS000G028082F03LogUp - q11EdgeS000G028082F03LogDown) / q11EdgeS000G028082F03LogDown)) = N3.frac (156446448402335699388504897087121109633045916996882326713386861107776255465854507418474332499069525941617351971246500404071503353005284690175092608843109179) (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G028082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((156446448402335699388504897087121109633045916996882326713386861107776255465854507418474332499069525941617351971246500404071503353005284690175092608843109179 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000) * (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 : Int) = (6461466938293675473357686812900522203061082580916709590092661814448490876459847038790624292192017935131212835961104870640838071079484735765046015844222227259 : Int) * 1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))))) + ((q11EdgeS000G028082F03LogUp - q11EdgeS000G028082F03LogDown) / q11EdgeS000G028082F03LogDown)) + ((q11EdgeS000G028082F03LogK : Rat) * L2.hi)) = N3.frac (6461466938293675473357686812900522203061082580916709590092661814448490876459847038790624292192017935131212835961104870640838071079484735765046015844222227259) (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905169746544 : Int) * 9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000 ≤ (32307334691460786043463692353786490063941504079947251413173975290733118872835154305855328571227223664362920182935105348391260228590301786765996080377878077401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 636698171635208805245024645924858004616682420710732233948980154388511362712575679955123529780759354782780641042187582696343476687188502316458064038829490176 rfl
  have hInt114 : (32307334691460786043463692353786490063941504079947251413173975290733118872835154305855328571227223664362920182935105348391260228590301786765996080377878077401 : Int) * 1099511627776 < ((3905169746544 : Int)+1) * 9096221793469538529017929889615627909959012325188239910684005554863459801643197564475476614674856862740838963692499681189007168632258560000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8459523621834329723772905243690769905342329904477507676735025400474948438930621884520353084894097507958058322650312098492663691945070057683541935961170509823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))))) + ((q11EdgeS000G028082F03LogK : Rat) * L2.lo))) = N3.frac (3905169746544) 1099511627776 := root129_rdn_cert (3905169746544 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905169746545 : Int)-1) * 1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 < (6461466938293675473357686812900522203061082580916709590092661814448490876459847038790624292192017935131212835961104870640838071079484735765046015844222227259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1796689287479176681898014904910795423704403861587680204772799261071668407769708028611501882481982812507966073214593936109005720876106236424267938223288745983 rfl
  have hInt118 : (6461466938293675473357686812900522203061082580916709590092661814448490876459847038790624292192017935131212835961104870640838071079484735765046015844222227259 : Int) * 1099511627776 ≤ (3905169746545 : Int) * 1819244358693907705803585977923125581991802465037647982136801110972691960328639512895095322934971372548167792738499936237801433726451712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22555071214731023905571073012330158287398603449967777364001849901023552558931484283593440452988560040201719523906000128795712850345475575732061776711254016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))))) + ((q11EdgeS000G028082F03LogUp - q11EdgeS000G028082F03LogDown) / q11EdgeS000G028082F03LogDown)) + ((q11EdgeS000G028082F03LogK : Rat) * L2.hi))) = N3.frac (3905169746545) 1099511627776 := root129_rup_cert (3905169746545 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G028082F03LogPositive.lo = N3.frac (244073109159) (68719476736) := rfl
  have hBridge121 : q11EdgeS000G028082F03LogPositive.hi = N3.frac (3905169746545) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905169746544 : Int) * 68719476736 = (244073109159 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))))) + ((q11EdgeS000G028082F03LogK : Rat) * L2.lo))) = q11EdgeS000G028082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905169746545 : Int) * 1099511627776 = (3905169746545 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F03LogY * q11EdgeS000G028082F03LogP6) / ((1 : Rat) - (q11EdgeS000G028082F03LogY ^ 2))))) + ((q11EdgeS000G028082F03LogUp - q11EdgeS000G028082F03LogDown) / q11EdgeS000G028082F03LogDown)) + ((q11EdgeS000G028082F03LogK : Rat) * L2.hi))) = q11EdgeS000G028082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G028082F03LogValue : QI := ⟨((244073109159 : Rat) / 68719476736), ((3905169746545 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082F03LogValue_exact : logI q11EdgeS000G028082F03LogArgument = q11EdgeS000G028082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082F03LogArgument q11EdgeS000G028082F03LogK q11EdgeS000G028082F03LogPositive q11EdgeS000G028082F03LogValue q11EdgeS000G028082F03LogK_exact q11EdgeS000G028082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F03LogArgument = N3.frac (872674598171082042568324107770503203940148761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (872674598171082042568324107770503203940148761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872674598171082042568324107770503203940148760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F03LogPositive.lo = N3.frac (244073109159) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G028082F03LogPositive.hi = N3.frac (3905169746545) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082F03LogValue.lo = N3.frac (244073109159) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G028082F03LogValue.hi = N3.frac (3905169746545) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (244073109159 : Int) * 68719476736 = (244073109159 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G028082F03LogPositive.lo = q11EdgeS000G028082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905169746545 : Int) * 1099511627776 = (3905169746545 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082F03LogPositive.hi = q11EdgeS000G028082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082F03AtanMagnitude : Rat := ((29540005654272668088069 : Rat) / 250328018050000000000)
def q11EdgeS000G028082F03AtanReduced : Rat := ((250328018050000000000 : Rat) / 29540005654272668088069)
def q11EdgeS000G028082F03AtanRatio : Rat := ((250328018050000000000 : Rat) / 29540005654272668088069)
def q11EdgeS000G028082F03AtanDown : Rat := ((9317485237 : Rat) / 1099511627776)
def q11EdgeS000G028082F03AtanUp : Rat := ((4658742619 : Rat) / 549755813888)
def q11EdgeS000G028082F03AtanIndex : Nat := 0
theorem q11EdgeS000G028082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082F03AtanArgument = q11EdgeS000G028082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082F03AtanArgument = N3.frac (29540005654272668088069) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (29540005654272668088069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29540005654272668088069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082F03AtanMagnitude = N3.frac (29540005654272668088069) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29540005654272668088069 : Int) * 250328018050000000000 = (29540005654272668088069 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082F03AtanArgument = q11EdgeS000G028082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082F03AtanMagnitude = q11EdgeS000G028082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G028082F03AtanMagnitude = N3.frac (29540005654272668088069) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (29540005654272668088069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29289677636222668088068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (29540005654272668088069 : Int) = (250328018050000000000 : Int) * 1 * (29540005654272668088069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082F03AtanMagnitude) = N3.frac (250328018050000000000) (29540005654272668088069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082F03AtanReduced = N3.frac (250328018050000000000) (29540005654272668088069) := rfl
  have hInt14 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 29540005654272668088069 = (250328018050000000000 : Int) * 29540005654272668088069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082F03AtanMagnitude) = q11EdgeS000G028082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082F03AtanIndex_exact : atIdx q11EdgeS000G028082F03AtanReduced = q11EdgeS000G028082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G028082F03AtanReduced = N3.frac (250328018050000000000) (29540005654272668088069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29540005654272668088069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29540005654272668088068 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 29540005654272668088069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27537381509872668088068 rfl
  have hBridge13 : q11EdgeS000G028082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082F03AtanIndex]
theorem q11EdgeS000G028082F03AtanRatio_exact : (q11EdgeS000G028082F03AtanReduced - (q11EdgeS000G028082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082F03AtanReduced * ((q11EdgeS000G028082F03AtanIndex : Rat) / 4)) = q11EdgeS000G028082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G028082F03AtanReduced = N3.frac (250328018050000000000) (29540005654272668088069) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 29540005654272668088069) * (29540005654272668088069 : Int) = (250328018050000000000 : Int) * 29540005654272668088069 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082F03AtanReduced - ((q11EdgeS000G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (29540005654272668088069) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29540005654272668088069 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082F03AtanReduced * ((q11EdgeS000G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082F03AtanReduced * ((q11EdgeS000G028082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (29540005654272668088069 : Int) = (250328018050000000000 : Int) * 29540005654272668088069 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F03AtanReduced - ((q11EdgeS000G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F03AtanReduced * ((q11EdgeS000G028082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (29540005654272668088069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082F03AtanRatio = N3.frac (250328018050000000000) (29540005654272668088069) := rfl
  have hInt35 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29540005654272668088069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 29540005654272668088069 = (250328018050000000000 : Int) * 29540005654272668088069 := rfl
  have hBridge38 : ((q11EdgeS000G028082F03AtanReduced - ((q11EdgeS000G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F03AtanReduced * ((q11EdgeS000G028082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082F03AtanDown_exact : rdn q11EdgeS000G028082F03AtanRatio = q11EdgeS000G028082F03AtanDown := by
  have hBridge1 : q11EdgeS000G028082F03AtanRatio = N3.frac (250328018050000000000) (29540005654272668088069) := rfl
  have hInt2 : 0 < (29540005654272668088069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9317485237 : Int) * 29540005654272668088069 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19513298473616076662647 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((9317485237 : Int)+1) * 29540005654272668088069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10026707180656591425421 rfl
  have hBridge5 : (rdn q11EdgeS000G028082F03AtanRatio) = N3.frac (9317485237) 1099511627776 := root129_rdn_cert (9317485237 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9317485237 : Int) * 1099511627776 = (9317485237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082F03AtanRatio) = q11EdgeS000G028082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082F03AtanUp_exact : rup q11EdgeS000G028082F03AtanRatio = q11EdgeS000G028082F03AtanUp := by
  have hBridge1 : q11EdgeS000G028082F03AtanRatio = N3.frac (250328018050000000000) (29540005654272668088069) := rfl
  have hInt2 : 0 < (29540005654272668088069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9317485238 : Int)-1) * 29540005654272668088069 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19513298473616076662646 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (9317485238 : Int) * 29540005654272668088069 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10026707180656591425422 rfl
  have hBridge5 : (rup q11EdgeS000G028082F03AtanRatio) = N3.frac (9317485238) 1099511627776 := root129_rup_cert (9317485238 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F03AtanUp = N3.frac (4658742619) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9317485238 : Int) * 549755813888 = (4658742619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082F03AtanRatio) = q11EdgeS000G028082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082F03AtanH0 : Rat := ((8947281657238442696930509406500915350052234998075799110340228477990066701608146779736445952885844120609928057253197844466813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G028082F03AtanH1 : Rat := ((2466958732832795057642925096423512101566363426207316490490446664738939529138452511961857401504021083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G028082F03AtanH2 : Rat := ((1224362213283928965457932637949665151555751590846842215252679059816088896013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G028082F03AtanH3 : Rat := ((144680581148226545438600708344670815439881756017679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G028082F03AtanH4 : Rat := ((13297402675980645505252415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G028082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F03AtanP1 : Rat := ((86815531141712946169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G028082F03AtanP2 : Rat := ((7536936447417730362554860589897891776561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G028082F03AtanP3 : Rat := ((654323140863905309292105660667852522448176091429376768944809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G028082F03AtanP4 : Rat := ((56805411012413798198291004289810896352911392461475135731971995351273868748986721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G028082F03AtanP5 : Rat := ((4931591928766013635221593204770453135182885562542131538188080769867288231298179903165377566368821849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G028082F03AtanP6 : Rat := ((428138772670006070023695889623016262255568411372238401054265379372682085267829402022797023844749794432721894487288046481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G028082F03AtanH6_exact : hsum (-q11EdgeS000G028082F03AtanDown ^ 2) 6 0 = q11EdgeS000G028082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge8 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (-86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082F03AtanH5_exact : hsum (-q11EdgeS000G028082F03AtanDown ^ 2) 5 1 = q11EdgeS000G028082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge8 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (-86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-86815531141712946169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH6)) = q11EdgeS000G028082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F03AtanDown ^ 2) 5 0 q11EdgeS000G028082F03AtanH6 q11EdgeS000G028082F03AtanH5 q11EdgeS000G028082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1fa518cc4fa6252c : q11EdgeS000G028082F03AtanH4 = N3.frac (13297402675980645505252415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanH4_exact : hsum (-q11EdgeS000G028082F03AtanDown ^ 2) 4 2 = q11EdgeS000G028082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge8 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (-86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F03AtanH4 = N3.frac (13297402675980645505252415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fa518cc4fa6252c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-86815531141712946169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-86815531141712946169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH5) = N3.frac (-86815531141712946169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-86815531141712946169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297402675980645505252415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH5)) = N3.frac (13297402675980645505252415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297402675980645505252415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297402675980645505252415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH5)) = q11EdgeS000G028082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F03AtanDown ^ 2) 4 1 q11EdgeS000G028082F03AtanH5 q11EdgeS000G028082F03AtanH4 q11EdgeS000G028082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81a2612ee13f3f03 : q11EdgeS000G028082F03AtanH3 = N3.frac (144680581148226545438600708344670815439881756017679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanH3_exact : hsum (-q11EdgeS000G028082F03AtanDown ^ 2) 3 3 = q11EdgeS000G028082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge8 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (-86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F03AtanH3 = N3.frac (144680581148226545438600708344670815439881756017679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81a2612ee13f3f03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F03AtanH4 = N3.frac (13297402675980645505252415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fa518cc4fa6252c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-86815531141712946169 : Int) * (13297402675980645505252415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1154421076120494794870013463029072293652248135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH4) = N3.frac (-1154421076120494794870013463029072293652248135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1154421076120494794870013463029072293652248135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144680581148226545438600708344670815439881756017679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH4)) = N3.frac (144680581148226545438600708344670815439881756017679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144680581148226545438600708344670815439881756017679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144680581148226545438600708344670815439881756017679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH4)) = q11EdgeS000G028082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F03AtanDown ^ 2) 3 2 q11EdgeS000G028082F03AtanH4 q11EdgeS000G028082F03AtanH3 q11EdgeS000G028082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_df1f16e0140b6bec : q11EdgeS000G028082F03AtanH2 = N3.frac (1224362213283928965457932637949665151555751590846842215252679059816088896013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanH2_exact : hsum (-q11EdgeS000G028082F03AtanDown ^ 2) 2 4 = q11EdgeS000G028082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge8 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (-86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F03AtanH2 = N3.frac (1224362213283928965457932637949665151555751590846842215252679059816088896013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df1f16e0140b6bec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F03AtanH3 = N3.frac (144680581148226545438600708344670815439881756017679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81a2612ee13f3f03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-86815531141712946169 : Int) * (144680581148226545438600708344670815439881756017679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-12560521498274988658506013035475982538949937592344545118807535939321751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH3) = N3.frac (-12560521498274988658506013035475982538949937592344545118807535939321751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-12560521498274988658506013035475982538949937592344545118807535939321751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224362213283928965457932637949665151555751590846842215252679059816088896013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH3)) = N3.frac (1224362213283928965457932637949665151555751590846842215252679059816088896013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224362213283928965457932637949665151555751590846842215252679059816088896013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224362213283928965457932637949665151555751590846842215252679059816088896013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH3)) = q11EdgeS000G028082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F03AtanDown ^ 2) 2 3 q11EdgeS000G028082F03AtanH3 q11EdgeS000G028082F03AtanH2 q11EdgeS000G028082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a2046fdf83491fb : q11EdgeS000G028082F03AtanH1 = N3.frac (2466958732832795057642925096423512101566363426207316490490446664738939529138452511961857401504021083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanH1_exact : hsum (-q11EdgeS000G028082F03AtanDown ^ 2) 1 5 = q11EdgeS000G028082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge8 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (-86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F03AtanH1 = N3.frac (2466958732832795057642925096423512101566363426207316490490446664738939529138452511961857401504021083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a2046fdf83491fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F03AtanH2 = N3.frac (1224362213283928965457932637949665151555751590846842215252679059816088896013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df1f16e0140b6bec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-86815531141712946169 : Int) * (1224362213283928965457932637949665151555751590846842215252679059816088896013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-106293655856087523324974202320590799760297114617458798386392295724254138187323314663808907724197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH2) = N3.frac (-106293655856087523324974202320590799760297114617458798386392295724254138187323314663808907724197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-106293655856087523324974202320590799760297114617458798386392295724254138187323314663808907724197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466958732832795057642925096423512101566363426207316490490446664738939529138452511961857401504021083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH2)) = N3.frac (2466958732832795057642925096423512101566363426207316490490446664738939529138452511961857401504021083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466958732832795057642925096423512101566363426207316490490446664738939529138452511961857401504021083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466958732832795057642925096423512101566363426207316490490446664738939529138452511961857401504021083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH2)) = q11EdgeS000G028082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F03AtanDown ^ 2) 1 4 q11EdgeS000G028082F03AtanH2 q11EdgeS000G028082F03AtanH1 q11EdgeS000G028082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a40956fd6db2166f : q11EdgeS000G028082F03AtanH0 = N3.frac (8947281657238442696930509406500915350052234998075799110340228477990066701608146779736445952885844120609928057253197844466813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanH0_exact : hsum (-q11EdgeS000G028082F03AtanDown ^ 2) 0 6 = q11EdgeS000G028082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge8 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (-86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F03AtanH0 = N3.frac (8947281657238442696930509406500915350052234998075799110340228477990066701608146779736445952885844120609928057253197844466813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a40956fd6db2166f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F03AtanH1 = N3.frac (2466958732832795057642925096423512101566363426207316490490446664738939529138452511961857401504021083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a2046fdf83491fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-86815531141712946169 : Int) * (2466958732832795057642925096423512101566363426207316490490446664738939529138452511961857401504021083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-214170332695566227250524489520794500195574077460361618006192423277308680207959655275196229833465315476433632372220081027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH1) = N3.frac (-214170332695566227250524489520794500195574077460361618006192423277308680207959655275196229833465315476433632372220081027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-214170332695566227250524489520794500195574077460361618006192423277308680207959655275196229833465315476433632372220081027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947281657238442696930509406500915350052234998075799110340228477990066701608146779736445952885844120609928057253197844466813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH1)) = N3.frac (8947281657238442696930509406500915350052234998075799110340228477990066701608146779736445952885844120609928057253197844466813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947281657238442696930509406500915350052234998075799110340228477990066701608146779736445952885844120609928057253197844466813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947281657238442696930509406500915350052234998075799110340228477990066701608146779736445952885844120609928057253197844466813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F03AtanDown ^ 2)) * q11EdgeS000G028082F03AtanH1)) = q11EdgeS000G028082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F03AtanDown ^ 2) 0 5 q11EdgeS000G028082F03AtanH1 q11EdgeS000G028082F03AtanH0 q11EdgeS000G028082F03AtanH1_exact hBridge33
theorem q11EdgeS000G028082F03AtanP0_exact : (q11EdgeS000G028082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_13c7e8dedc7b0452 : q11EdgeS000G028082F03AtanP1 = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanP1_exact : (q11EdgeS000G028082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G028082F03AtanP1 = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13c7e8dedc7b0452
  have hBridge2 : q11EdgeS000G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge10 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (86815531141712946169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F03AtanP0 * (q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86815531141712946169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (86815531141712946169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F03AtanP0 * (q11EdgeS000G028082F03AtanDown ^ 2)) = q11EdgeS000G028082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03AtanDown ^ 2) 0 q11EdgeS000G028082F03AtanP0 q11EdgeS000G028082F03AtanP1 q11EdgeS000G028082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c557f18883a47211 : q11EdgeS000G028082F03AtanP2 = N3.frac (7536936447417730362554860589897891776561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanP2_exact : (q11EdgeS000G028082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G028082F03AtanP2 = N3.frac (7536936447417730362554860589897891776561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c557f18883a47211
  have hBridge2 : q11EdgeS000G028082F03AtanP1 = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13c7e8dedc7b0452
  have hBridge3 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge10 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86815531141712946169 : Int) * (86815531141712946169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7536936447417730362554860589897891776561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F03AtanP1 * (q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (7536936447417730362554860589897891776561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7536936447417730362554860589897891776561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7536936447417730362554860589897891776561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F03AtanP1 * (q11EdgeS000G028082F03AtanDown ^ 2)) = q11EdgeS000G028082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03AtanDown ^ 2) 1 q11EdgeS000G028082F03AtanP1 q11EdgeS000G028082F03AtanP2 q11EdgeS000G028082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_659787e0226b66ca : q11EdgeS000G028082F03AtanP3 = N3.frac (654323140863905309292105660667852522448176091429376768944809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanP3_exact : (q11EdgeS000G028082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G028082F03AtanP3 = N3.frac (654323140863905309292105660667852522448176091429376768944809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_659787e0226b66ca
  have hBridge2 : q11EdgeS000G028082F03AtanP2 = N3.frac (7536936447417730362554860589897891776561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c557f18883a47211
  have hBridge3 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge10 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7536936447417730362554860589897891776561 : Int) * (86815531141712946169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (654323140863905309292105660667852522448176091429376768944809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F03AtanP2 * (q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (654323140863905309292105660667852522448176091429376768944809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (654323140863905309292105660667852522448176091429376768944809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (654323140863905309292105660667852522448176091429376768944809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F03AtanP2 * (q11EdgeS000G028082F03AtanDown ^ 2)) = q11EdgeS000G028082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03AtanDown ^ 2) 2 q11EdgeS000G028082F03AtanP2 q11EdgeS000G028082F03AtanP3 q11EdgeS000G028082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_51aafff92b5b84e3 : q11EdgeS000G028082F03AtanP4 = N3.frac (56805411012413798198291004289810896352911392461475135731971995351273868748986721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanP4_exact : (q11EdgeS000G028082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G028082F03AtanP4 = N3.frac (56805411012413798198291004289810896352911392461475135731971995351273868748986721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51aafff92b5b84e3
  have hBridge2 : q11EdgeS000G028082F03AtanP3 = N3.frac (654323140863905309292105660667852522448176091429376768944809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_659787e0226b66ca
  have hBridge3 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge10 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (654323140863905309292105660667852522448176091429376768944809 : Int) * (86815531141712946169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (56805411012413798198291004289810896352911392461475135731971995351273868748986721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F03AtanP3 * (q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (56805411012413798198291004289810896352911392461475135731971995351273868748986721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56805411012413798198291004289810896352911392461475135731971995351273868748986721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (56805411012413798198291004289810896352911392461475135731971995351273868748986721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F03AtanP3 * (q11EdgeS000G028082F03AtanDown ^ 2)) = q11EdgeS000G028082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03AtanDown ^ 2) 3 q11EdgeS000G028082F03AtanP3 q11EdgeS000G028082F03AtanP4 q11EdgeS000G028082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_275b831e37e834f2 : q11EdgeS000G028082F03AtanP5 = N3.frac (4931591928766013635221593204770453135182885562542131538188080769867288231298179903165377566368821849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanP5_exact : (q11EdgeS000G028082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G028082F03AtanP5 = N3.frac (4931591928766013635221593204770453135182885562542131538188080769867288231298179903165377566368821849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_275b831e37e834f2
  have hBridge2 : q11EdgeS000G028082F03AtanP4 = N3.frac (56805411012413798198291004289810896352911392461475135731971995351273868748986721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51aafff92b5b84e3
  have hBridge3 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge10 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56805411012413798198291004289810896352911392461475135731971995351273868748986721 : Int) * (86815531141712946169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4931591928766013635221593204770453135182885562542131538188080769867288231298179903165377566368821849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F03AtanP4 * (q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (4931591928766013635221593204770453135182885562542131538188080769867288231298179903165377566368821849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4931591928766013635221593204770453135182885562542131538188080769867288231298179903165377566368821849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4931591928766013635221593204770453135182885562542131538188080769867288231298179903165377566368821849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F03AtanP4 * (q11EdgeS000G028082F03AtanDown ^ 2)) = q11EdgeS000G028082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03AtanDown ^ 2) 4 q11EdgeS000G028082F03AtanP4 q11EdgeS000G028082F03AtanP5 q11EdgeS000G028082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_13e23392a5d69f87 : q11EdgeS000G028082F03AtanP6 = N3.frac (428138772670006070023695889623016262255568411372238401054265379372682085267829402022797023844749794432721894487288046481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanP6_exact : (q11EdgeS000G028082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G028082F03AtanP6 = N3.frac (428138772670006070023695889623016262255568411372238401054265379372682085267829402022797023844749794432721894487288046481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13e23392a5d69f87
  have hBridge2 : q11EdgeS000G028082F03AtanP5 = N3.frac (4931591928766013635221593204770453135182885562542131538188080769867288231298179903165377566368821849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_275b831e37e834f2
  have hBridge3 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9317485237 : Int) * (9317485237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (86815531141712946169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F03AtanDown ^ 2) = (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanDown) := pow_two q11EdgeS000G028082F03AtanDown
  have hBridge10 : (q11EdgeS000G028082F03AtanDown ^ 2) = N3.frac (86815531141712946169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4931591928766013635221593204770453135182885562542131538188080769867288231298179903165377566368821849 : Int) * (86815531141712946169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (428138772670006070023695889623016262255568411372238401054265379372682085267829402022797023844749794432721894487288046481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F03AtanP5 * (q11EdgeS000G028082F03AtanDown ^ 2)) = N3.frac (428138772670006070023695889623016262255568411372238401054265379372682085267829402022797023844749794432721894487288046481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (428138772670006070023695889623016262255568411372238401054265379372682085267829402022797023844749794432721894487288046481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (428138772670006070023695889623016262255568411372238401054265379372682085267829402022797023844749794432721894487288046481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F03AtanP5 * (q11EdgeS000G028082F03AtanDown ^ 2)) = q11EdgeS000G028082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F03AtanDown ^ 2) 5 q11EdgeS000G028082F03AtanP5 q11EdgeS000G028082F03AtanP6 q11EdgeS000G028082F03AtanP5_exact hBridge19
def q11EdgeS000G028082F03AtanSeries : QI := ⟨((1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Rat) / (45045 * 2 ^ 520)), ((1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G028082F03AtanShifted : QI := ⟨((1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Rat) / (45045 * 2 ^ 520)), ((1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G028082F03AtanPositive : QI := ⟨((4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G028082F03AtanValue : QI := ⟨((1717791563967 : Rat) / 1099511627776), ((1717791563969 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8afaf217e8b4d8e5 : q11EdgeS000G028082F03AtanSeries.lo = N3.frac (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8691209d99fd2655 : q11EdgeS000G028082F03AtanSeries.hi = N3.frac (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanSeries_exact : atser q11EdgeS000G028082F03AtanRatio = q11EdgeS000G028082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082F03AtanRatio q11EdgeS000G028082F03AtanDown q11EdgeS000G028082F03AtanUp q11EdgeS000G028082F03AtanH0 q11EdgeS000G028082F03AtanP6 q11EdgeS000G028082F03AtanSeries
    q11EdgeS000G028082F03AtanDown_exact q11EdgeS000G028082F03AtanUp_exact q11EdgeS000G028082F03AtanH0_exact q11EdgeS000G028082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F03AtanDown = N3.frac (9317485237) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082F03AtanUp = N3.frac (4658742619) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082F03AtanH0 = N3.frac (8947281657238442696930509406500915350052234998075799110340228477990066701608146779736445952885844120609928057253197844466813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a40956fd6db2166f
  have hBridge7 : q11EdgeS000G028082F03AtanP6 = N3.frac (428138772670006070023695889623016262255568411372238401054265379372682085267829402022797023844749794432721894487288046481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13e23392a5d69f87
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (9317485237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9317485237 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9317485237 : Int) * (8947281657238442696930509406500915350052234998075799110340228477990066701608146779736445952885844120609928057253197844466813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (83366164752600084017520486609961910601098386773425981617572812890879425924879191779123425916862250140066252109088761686859752263939681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanH0) = N3.frac (83366164752600084017520486609961910601098386773425981617572812890879425924879191779123425916862250140066252109088761686859752263939681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9317485237 : Int) * (428138772670006070023695889623016262255568411372238401054265379372682085267829402022797023844749794432721894487288046481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3989176693740080630146174691740035518977178994004374213467602908185169650577375644381949207120993189585671041611978057253287300997 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanP6) = N3.frac (3989176693740080630146174691740035518977178994004374213467602908185169650577375644381949207120993189585671041611978057253287300997) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3989176693740080630146174691740035518977178994004374213467602908185169650577375644381949207120993189585671041611978057253287300997 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3989176693740080630146174691740035518977178994004374213467602908185169650577375644381949207120993189585671041611978057253287300997 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanP6) / (13 : Rat)) = N3.frac (3989176693740080630146174691740035518977178994004374213467602908185169650577375644381949207120993189585671041611978057253287300997) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((83366164752600084017520486609961910601098386773425981617572812890879425924879191779123425916862250140066252109088761686859752263939681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3989176693740080630146174691740035518977178994004374213467602908185169650577375644381949207120993189585671041611978057253287300997 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanH0) - ((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanP6) / (13 : Rat))) = N3.frac (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((83366164752600084017520486609961910601098386773425981617572812890879425924879191779123425916862250140066252109088761686859752263939681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3989176693740080630146174691740035518977178994004374213467602908185169650577375644381949207120993189585671041611978057253287300997 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1310185617671648457878572907718012173004570281016239639063983800195212155507189313110317780257713848879410093514855389553970438773664318729839306319354206162733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanH0) + ((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanP6) / (13 : Rat))) = N3.frac (1310185617671648457878572907718012173004570281016239639063983800195212155507189313110317780257713848879410093514855389553970438773664318729839306319354206162733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4658742619 : Int) * 1099511627776 - (9317485237 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G028082F03AtanUp - q11EdgeS000G028082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1310185617671648457878572907718012173004570281016239639063983800195212155507189313110317780257713848879410093514855389553970438773664318729839306319354206162733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanH0) + ((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F03AtanUp - q11EdgeS000G028082F03AtanDown)) = N3.frac (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082F03AtanSeries.lo = N3.frac (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8afaf217e8b4d8e5
  have hBridge52 : q11EdgeS000G028082F03AtanSeries.hi = N3.frac (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8691209d99fd2655
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanH0) - ((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanP6) / (13 : Rat))) = q11EdgeS000G028082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanH0) + ((q11EdgeS000G028082F03AtanDown * q11EdgeS000G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F03AtanUp - q11EdgeS000G028082F03AtanDown)) = q11EdgeS000G028082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8dde88c3fc34fa0e : q11EdgeS000G028082F03AtanShifted.lo = N3.frac (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12534dc001524c76 : q11EdgeS000G028082F03AtanShifted.hi = N3.frac (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanShifted_exact : atanS q11EdgeS000G028082F03AtanReduced = q11EdgeS000G028082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082F03AtanReduced q11EdgeS000G028082F03AtanRatio q11EdgeS000G028082F03AtanIndex q11EdgeS000G028082F03AtanSeries q11EdgeS000G028082F03AtanShifted
    q11EdgeS000G028082F03AtanIndex_exact q11EdgeS000G028082F03AtanRatio_exact q11EdgeS000G028082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F03AtanSeries.lo = N3.frac (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8afaf217e8b4d8e5
  have hBridge5 : q11EdgeS000G028082F03AtanSeries.hi = N3.frac (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8691209d99fd2655
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082F03AtanSeries.lo) = N3.frac (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082F03AtanSeries.hi) = N3.frac (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082F03AtanShifted.lo = N3.frac (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8dde88c3fc34fa0e
  have hBridge17 : q11EdgeS000G028082F03AtanShifted.hi = N3.frac (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12534dc001524c76
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082F03AtanSeries.lo) = q11EdgeS000G028082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082F03AtanSeries.hi) = q11EdgeS000G028082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c2e5816091c3a44b : q11EdgeS000G028082F03AtanPositive.lo = N3.frac (4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29a0b640970a2194 : q11EdgeS000G028082F03AtanPositive.hi = N3.frac (4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F03AtanPositive_exact : atanP q11EdgeS000G028082F03AtanMagnitude = q11EdgeS000G028082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082F03AtanMagnitude q11EdgeS000G028082F03AtanReduced q11EdgeS000G028082F03AtanShifted q11EdgeS000G028082F03AtanPositive
    q11EdgeS000G028082F03AtanReduced_exact q11EdgeS000G028082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F03AtanMagnitude = N3.frac (29540005654272668088069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (29540005654272668088069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29289677636222668088068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082F03AtanShifted.lo = N3.frac (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8dde88c3fc34fa0e
  have hBridge24 : q11EdgeS000G028082F03AtanShifted.hi = N3.frac (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12534dc001524c76
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1310185617812267621327556777780596220220603457258685242400327425685662880753514183085454122616033037291905089355749793666334200101989772794312847130976047140653 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F03AtanShifted.hi) = N3.frac (4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1310185617671648457878572880073017685385811514103249025305537653683361727056876013779829626534488170378196877947947384205487634944964000358831369554073210253523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F03AtanShifted.lo) = N3.frac (4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082F03AtanPositive.lo = N3.frac (4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2e5816091c3a44b
  have hBridge46 : q11EdgeS000G028082F03AtanPositive.hi = N3.frac (4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29a0b640970a2194
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F03AtanShifted.hi) = q11EdgeS000G028082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F03AtanShifted.lo) = q11EdgeS000G028082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082F03AtanValue_exact : atanI q11EdgeS000G028082F03AtanArgument = q11EdgeS000G028082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082F03AtanArgument q11EdgeS000G028082F03AtanMagnitude q11EdgeS000G028082F03AtanPositive q11EdgeS000G028082F03AtanValue
    q11EdgeS000G028082F03AtanMagnitude_exact q11EdgeS000G028082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F03AtanArgument = N3.frac (29540005654272668088069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (29540005654272668088069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29540005654272668088069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F03AtanPositive.lo = N3.frac (4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2e5816091c3a44b
  have hBridge10 : q11EdgeS000G028082F03AtanPositive.hi = N3.frac (4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29a0b640970a2194
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717791563967 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1016462213764624782324288312942728665010503284996937915536547907693656387400635578877003481048627425441455458018148401485030267931220670038196878367951304640112748749737951232 rfl
  have hInt13 : (4607284788223451093046298956709771810598597831072924670815221118622684462927060375552592502203703646801624895203008618728192728008214009169419853228216274062372883452044436807 : Int) * 1099511627776 < ((1717791563967 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1932535384889009428370594284929255411221469534283259153308949285824150549780335727617334545127779629735778355712370466487173558490967480563546792137317533759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G028082F03AtanPositive.lo) = N3.frac (1717791563967) 1099511627776 := root129_rdn_cert (1717791563967 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717791563969 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1016462229976911112097705595025337086798828427867306981545536183989853532039972410154478951732085416411159123169417485193651466321174343627601848057178089145878453218101428223 rfl
  have hInt17 : (4607284788226133190752560513796888754365443367245638706054908924842542425232359603946207394740284941988303971568322920419881787189877501573617295806541944828029802793340312249 : Int) * 1099511627776 ≤ (1717791563969 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1932535368676723098597177002846646989433144391412890087299961009527953405140998896339859074444321638766074690561101382778552360101013806974141822448090749254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G028082F03AtanPositive.hi) = N3.frac (1717791563969) 1099511627776 := root129_rup_cert (1717791563969 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082F03AtanValue.lo = N3.frac (1717791563967) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G028082F03AtanValue.hi = N3.frac (1717791563969) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717791563967 : Int) * 1099511627776 = (1717791563967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082F03AtanPositive.lo) = q11EdgeS000G028082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717791563969 : Int) * 1099511627776 = (1717791563969 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082F03AtanPositive.hi) = q11EdgeS000G028082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082F03 : EV := ⟨⟨((2561755522413 : Rat) / 549755813888), ((2561755522415 : Rat) / 549755813888)⟩, ⟨((244073109159 : Rat) / 137438953472), ((3905169746545 : Rat) / 2199023255552)⟩, ⟨((1717791563967 : Rat) / 1099511627776), ((1717791563969 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G028082F03AtU_exact : edge q11EdgeS000G028082F03U q11EdgeS000G028082Y = q11EdgeS000G028082F03 := by
  refine q11Edge082_exact q11EdgeS000G028082F03U q11EdgeS000G028082Y q11EdgeS000G028082F03LogArgument q11EdgeS000G028082F03AtanArgument q11EdgeS000G028082F03LogValue q11EdgeS000G028082F03AtanValue q11EdgeS000G028082F03
    q11EdgeS000G028082F03LogArgument_exact q11EdgeS000G028082F03AtanArgument_exact q11EdgeS000G028082F03LogValue_exact q11EdgeS000G028082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F03U = N3.frac (29540005654272668088069) (5002389890224093405000) := rfl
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
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (29540005654272668088069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29540005654272668088069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082F03LogValue.lo = N3.frac (244073109159) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G028082F03LogValue.hi = N3.frac (3905169746545) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (244073109159 : Int) * (137438953472 : Int) = (244073109159 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.lo) = N3.frac (244073109159) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905169746545 : Int) * (2199023255552 : Int) = (3905169746545 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.hi) = N3.frac (3905169746545) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082F03AtanValue.lo = N3.frac (1717791563967) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G028082F03AtanValue.hi = N3.frac (1717791563969) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((244073109159 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (106634155687 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.lo) - (1 : Rat)) = N3.frac (106634155687) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687523231371312361143177052160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29540005654272668088069 : Int) * (106634155687 : Int) * (687523231371312361143177052160000 : Int) = (3149973561932571985652026373198403 : Int) * 5002389890224093405000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.lo) - (1 : Rat))) = N3.frac (3149973561932571985652026373198403) (687523231371312361143177052160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (1717791563967 : Int) * (8594040392141404514289713152 : Int) = (671892746298232665006796875 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082F03AtanValue.lo) = N3.frac (671892746298232665006796875) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687523231371312361143177052160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687523231371312361143177052160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3149973561932571985652026373198403 : Int) * 8594040392141404514289713152 + (671892746298232665006796875 : Int) * 687523231371312361143177052160000) * (687523231371312361143177052160000 : Int) = (3203724981636430598852570123198403 : Int) * 687523231371312361143177052160000 * 8594040392141404514289713152 := rfl
  have hBridge57 : ((q11EdgeS000G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F03AtanValue.lo)) = N3.frac (3203724981636430598852570123198403) (687523231371312361143177052160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905169746545 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706146490993 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706146490993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29540005654272668088069 : Int) * (1706146490993 : Int) * (11000371701940997778290832834560000 : Int) = (50399576990950691776086694639262517 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.hi) - (1 : Rat))) = N3.frac (50399576990950691776086694639262517) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (1717791563969 : Int) * (8594040392141404514289713152 : Int) = (671892746299014940063203125 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082F03AtanValue.hi) = N3.frac (671892746299014940063203125) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50399576990950691776086694639262517 : Int) * 8594040392141404514289713152 + (671892746299014940063203125 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (51259599706213430899367594639262517 : Int) * 11000371701940997778290832834560000 * 8594040392141404514289713152 := rfl
  have hBridge77 : ((q11EdgeS000G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F03AtanValue.hi)) = N3.frac (51259599706213430899367594639262517) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687523231371312361143177052160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5123511044826 : Int) * 687523231371312361143177052160000 ≤ (3203724981636430598852570123198403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327179763355751705672641809481728 rfl
  have hInt80 : (3203724981636430598852570123198403 : Int) * 1099511627776 < ((5123511044826 : Int)+1) * 687523231371312361143177052160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360343468015560655470535242678271 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F03AtanValue.lo))) = N3.frac (5123511044826) 1099511627776 := root129_rdn_cert (5123511044826 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5123511044830 : Int)-1) * 11000371701940997778290832834560000 < (51259599706213430899367594639262517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5814295075727000772176286362632191 rfl
  have hInt84 : (51259599706213430899367594639262517 : Int) * 1099511627776 ≤ (5123511044830 : Int) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5186076626213997006114546471927808 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F03AtanValue.hi))) = N3.frac (5123511044830) 1099511627776 := root129_rup_cert (5123511044830 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082F03.g.lo = N3.frac (2561755522413) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5123511044826 : Int) * 549755813888 = (2561755522413 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F03AtanValue.lo))) = q11EdgeS000G028082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082F03.g.hi = N3.frac (2561755522415) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5123511044830 : Int) * 549755813888 = (2561755522415 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F03AtanValue.hi))) = q11EdgeS000G028082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082F03.l.lo = N3.frac (244073109159) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (244073109159 : Int) * 137438953472 = (244073109159 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.lo) = q11EdgeS000G028082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082F03.l.hi = N3.frac (3905169746545) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905169746545 : Int) * 2199023255552 = (3905169746545 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F03LogValue.hi) = q11EdgeS000G028082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082F03.a.lo = N3.frac (1717791563967) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717791563967 : Int) * 1099511627776 = (1717791563967 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G028082F03AtanValue.lo = q11EdgeS000G028082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082F03.a.hi = N3.frac (1717791563969) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717791563969 : Int) * 1099511627776 = (1717791563969 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G028082F03AtanValue.hi = q11EdgeS000G028082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082F03_exact : edge (q11EdgeS000G028082X + frequencyEdge 3) q11EdgeS000G028082Y = q11EdgeS000G028082F03 := by
  rw [q11EdgeS000G028082F03U_exact]
  exact q11EdgeS000G028082F03AtU_exact

end Li2Lean.P0.Q11Data
end
