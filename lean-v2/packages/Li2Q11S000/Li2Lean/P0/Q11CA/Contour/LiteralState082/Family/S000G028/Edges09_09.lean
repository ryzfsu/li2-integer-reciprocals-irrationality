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
def q11EdgeS000G028082F00U : Rat := ((14532835983600387873069 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082F00LogArgument : Rat := ((211265985842851094386150965281782317655478761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082F00AtanArgument : Rat := ((14532835983600387873069 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082F00U_exact : q11EdgeS000G028082X + frequencyEdge 0 = q11EdgeS000G028082F00U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 2 + (1 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (14532835983600387873069 : Int) * 5002389890224093405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G028082X + frequencyEdge 0) = N3.frac (14532835983600387873069) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082F00U = N3.frac (14532835983600387873069) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532835983600387873069 : Int) * 5002389890224093405000 = (14532835983600387873069 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X + frequencyEdge 0) = q11EdgeS000G028082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082F00LogArgument_exact : q11EdgeS000G028082F00U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082F00LogArgument := by
  have hBridge1 : q11EdgeS000G028082F00U = N3.frac (14532835983600387873069) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532835983600387873069 : Int) * (14532835983600387873069 : Int) * (25023904613816217267225568754164494025000000 : Int) = (211203321726230253260348465281782317655478761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082F00U * q11EdgeS000G028082F00U) = N3.frac (211203321726230253260348465281782317655478761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00U ^ 2) = (q11EdgeS000G028082F00U * q11EdgeS000G028082F00U) := pow_two q11EdgeS000G028082F00U
  have hBridge8 : (q11EdgeS000G028082F00U ^ 2) = N3.frac (211203321726230253260348465281782317655478761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211203321726230253260348465281782317655478761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (211265985842851094386150965281782317655478761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082F00U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (211265985842851094386150965281782317655478761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082F00LogArgument = N3.frac (211265985842851094386150965281782317655478761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211265985842851094386150965281782317655478761 : Int) * 25023904613816217267225568754164494025000000 = (211265985842851094386150965281782317655478761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082F00U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082F00AtanArgument_exact : q11EdgeS000G028082F00U / q11EdgeS000G028082Y = q11EdgeS000G028082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G028082F00U = N3.frac (14532835983600387873069) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532835983600387873069 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (14532835983600387873069 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082F00U / q11EdgeS000G028082Y) = N3.frac (14532835983600387873069) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082F00AtanArgument = N3.frac (14532835983600387873069) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532835983600387873069 : Int) * 250328018050000000000 = (14532835983600387873069 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082F00U / q11EdgeS000G028082Y) = q11EdgeS000G028082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082F00LogK : Int := 3
def q11EdgeS000G028082F00LogDown : Rat := ((18130274111 : Rat) / 17179869184)
def q11EdgeS000G028082F00LogUp : Rat := ((1160337543105 : Rat) / 1099511627776)
def q11EdgeS000G028082F00LogY : Rat := ((950404927 : Rat) / 35310143295)
theorem q11EdgeS000G028082F00LogK_exact : logRed q11EdgeS000G028082F00LogArgument = q11EdgeS000G028082F00LogK := by
  have hBridge1 : q11EdgeS000G028082F00LogArgument = N3.frac (211265985842851094386150965281782317655478761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7451558933998751490618176124074202569557159 : Int) * 211265985842851094386150965281782317655478761 + (62910283928598763669321452471591739570408076 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082F00LogArgument.num = (211265985842851094386150965281782317655478761 : Int) ∧ q11EdgeS000G028082F00LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (-7451558933998751490618176124074202569557159) (62910283928598763669321452471591739570408076) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211265985842851094386150965281782317655478761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211265985842851094386150965281782317655478761 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211265985842851094386150965281782317655478761 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200191236910529738137804550033315952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211265985842851094386150965281782317655478761 : Int) * 1 * (200191236910529738137804550033315952200000000 : Int) = (211265985842851094386150965281782317655478761 : Int) * 25023904613816217267225568754164494025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082F00LogArgument / pow2z (3 : Int)) = N3.frac (211265985842851094386150965281782317655478761) (200191236910529738137804550033315952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200191236910529738137804550033315952200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200191236910529738137804550033315952199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211265985842851094386150965281782317655478761 : Int) * 3 ≤ (4 : Int) * 200191236910529738137804550033315952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166966990113565669392765304287916855833563717 rfl
  have hBridge42 : (q11EdgeS000G028082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200191236910529738137804550033315952200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200191236910529738137804550033315952199999999 rfl
  have hInt45 : (2 : Int) * 200191236910529738137804550033315952200000000 ≤ (211265985842851094386150965281782317655478761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233415483707493806882843795778715048566436283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G028082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G028082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211265985842851094386150965281782317655478761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G028082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G028082F00LogDown_exact : rdn (q11EdgeS000G028082F00LogArgument / pow2z q11EdgeS000G028082F00LogK) = q11EdgeS000G028082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F00LogArgument = N3.frac (211265985842851094386150965281782317655478761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200191236910529738137804550033315952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211265985842851094386150965281782317655478761 : Int) * 1 * (200191236910529738137804550033315952200000000 : Int) = (211265985842851094386150965281782317655478761 : Int) * 25023904613816217267225568754164494025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F00LogArgument / pow2z q11EdgeS000G028082F00LogK) = N3.frac (211265985842851094386150965281782317655478761) (200191236910529738137804550033315952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200191236910529738137804550033315952200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160337543104 : Int) * 200191236910529738137804550033315952200000000 ≤ (211265985842851094386150965281782317655478761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59702303351243582036065281951052842905665536 rfl
  have hInt18 : (211265985842851094386150965281782317655478761 : Int) * 1099511627776 < ((1160337543104 : Int)+1) * 200191236910529738137804550033315952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140488933559286156101739268082263109294334463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082F00LogArgument / pow2z q11EdgeS000G028082F00LogK)) = N3.frac (1160337543104) 1099511627776 := root129_rdn_cert (1160337543104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F00LogDown = N3.frac (18130274111) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160337543104 : Int) * 17179869184 = (18130274111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082F00LogArgument / pow2z q11EdgeS000G028082F00LogK)) = q11EdgeS000G028082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F00LogUp_exact : rup (q11EdgeS000G028082F00LogArgument / pow2z q11EdgeS000G028082F00LogK) = q11EdgeS000G028082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F00LogArgument = N3.frac (211265985842851094386150965281782317655478761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200191236910529738137804550033315952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211265985842851094386150965281782317655478761 : Int) * 1 * (200191236910529738137804550033315952200000000 : Int) = (211265985842851094386150965281782317655478761 : Int) * 25023904613816217267225568754164494025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F00LogArgument / pow2z q11EdgeS000G028082F00LogK) = N3.frac (211265985842851094386150965281782317655478761) (200191236910529738137804550033315952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200191236910529738137804550033315952200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160337543105 : Int)-1) * 200191236910529738137804550033315952200000000 < (211265985842851094386150965281782317655478761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59702303351243582036065281951052842905665535 rfl
  have hInt18 : (211265985842851094386150965281782317655478761 : Int) * 1099511627776 ≤ (1160337543105 : Int) * 200191236910529738137804550033315952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140488933559286156101739268082263109294334464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082F00LogArgument / pow2z q11EdgeS000G028082F00LogK)) = N3.frac (1160337543105) 1099511627776 := root129_rup_cert (1160337543105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F00LogUp = N3.frac (1160337543105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160337543105 : Int) * 1099511627776 = (1160337543105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082F00LogArgument / pow2z q11EdgeS000G028082F00LogK)) = q11EdgeS000G028082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F00LogY_exact : logCoordinate q11EdgeS000G028082F00LogDown = q11EdgeS000G028082F00LogY := by
  have hBridge1 : q11EdgeS000G028082F00LogDown = N3.frac (18130274111) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((18130274111 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (950404927 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082F00LogDown - (1 : Rat)) = N3.frac (950404927) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((18130274111 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (35310143295 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082F00LogDown + (1 : Rat)) = N3.frac (35310143295) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (950404927 : Int) * 17179869184 * (35310143295 : Int) = (950404927 : Int) * 17179869184 * (35310143295 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082F00LogDown - (1 : Rat)) / (q11EdgeS000G028082F00LogDown + (1 : Rat))) = N3.frac (950404927) (35310143295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082F00LogDown = ((q11EdgeS000G028082F00LogDown - (1 : Rat)) / (q11EdgeS000G028082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082F00LogDown = N3.frac (950404927) (35310143295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt23 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (950404927 : Int) * 35310143295 = (950404927 : Int) * 35310143295 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082F00LogDown = q11EdgeS000G028082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082F00LogH0 : Rat := ((33150676508683782100169385116019139653620025528285310215446810523552755973122297114586098364134656481973124 : Rat) / 33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875)
def q11EdgeS000G028082F00LogH1 : Rat := ((8864538005757002663452376592255473916777060214067766526888147862582370354424409967481 : Rat) / 26582053347938510016282158720279847165673496448035272121481438691943466336322941796875)
def q11EdgeS000G028082F00LogH2 : Rat := ((4266230993491899097712867002886707475972524099169844815891935264 : Rat) / 21320116094955128793334165893877506874013369684533460438475796875)
def q11EdgeS000G028082F00LogH3 : Rat := ((2444203462110033709376367883688502580610641 : Rat) / 17099783239191180173651416309169067740356875)
def q11EdgeS000G028082F00LogH4 : Rat := ((1524777537819462322804 : Rat) / 13714868414647768027275)
def q11EdgeS000G028082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F00LogP1 : Rat := ((903269525265875329 : Rat) / 1246806219513433457025)
def q11EdgeS000G028082F00LogP2 : Rat := ((815895835274039789340787140570858241 : Rat) / 1554525749017380015786492391742642521850625)
def q11EdgeS000G028082F00LogP3 : Rat := ((736973843794386738982167997739619826308651707638236289 : Rat) / 1938192372268648072121287808534318806728488153139405494406890625)
def q11EdgeS000G028082F00LogP4 : Rat := ((665686014017523070569949053368588515722691009003564192917520611317614081 : Rat) / 2416550304358046365116559883661804287788499677094115647407403517449406030574812890625)
def q11EdgeS000G028082F00LogP5 : Rat := ((601293889857740893617866918863320020594902169307812296627781798727136157476533292280907649 : Rat) / 3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625)
def q11EdgeS000G028082F00LogP6 : Rat := ((543130446437073145342902806602288982256749016400093581951663863776062957850942532662130717545736206596491521 : Rat) / 3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625)
theorem q11EdgeS000G028082F00LogH6_exact : hsum (q11EdgeS000G028082F00LogY ^ 2) 6 0 = q11EdgeS000G028082F00LogH6 := by
  have hBridge1 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt2 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge6 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge8 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082F00LogH5_exact : hsum (q11EdgeS000G028082F00LogY ^ 2) 5 1 = q11EdgeS000G028082F00LogH5 := by
  have hBridge1 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt2 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge6 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge8 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903269525265875329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1246806219513433457025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH6)) = q11EdgeS000G028082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 5 0 q11EdgeS000G028082F00LogH6 q11EdgeS000G028082F00LogH5 q11EdgeS000G028082F00LogH6_exact hBridge32
theorem q11EdgeS000G028082F00LogH4_exact : hsum (q11EdgeS000G028082F00LogY ^ 2) 4 2 = q11EdgeS000G028082F00LogH4 := by
  have hBridge1 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt2 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge6 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge8 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F00LogH4 = N3.frac (1524777537819462322804) (13714868414647768027275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13714868414647768027275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903269525265875329 : Int) * (1 : Int) * (13714868414647768027275 : Int) = (903269525265875329 : Int) * 1246806219513433457025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH5) = N3.frac (903269525265875329) (13714868414647768027275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13714868414647768027275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13714868414647768027275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13714868414647768027275 + (903269525265875329 : Int) * 9) * (13714868414647768027275 : Int) = (1524777537819462322804 : Int) * 9 * 13714868414647768027275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH5)) = N3.frac (1524777537819462322804) (13714868414647768027275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13714868414647768027275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13714868414647768027275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1524777537819462322804 : Int) * 13714868414647768027275 = (1524777537819462322804 : Int) * 13714868414647768027275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH5)) = q11EdgeS000G028082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 4 1 q11EdgeS000G028082F00LogH5 q11EdgeS000G028082F00LogH4 q11EdgeS000G028082F00LogH5_exact hBridge32
theorem q11EdgeS000G028082F00LogH3_exact : hsum (q11EdgeS000G028082F00LogY ^ 2) 3 3 = q11EdgeS000G028082F00LogH3 := by
  have hBridge1 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt2 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge6 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge8 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F00LogH3 = N3.frac (2444203462110033709376367883688502580610641) (17099783239191180173651416309169067740356875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F00LogH4 = N3.frac (1524777537819462322804) (13714868414647768027275) := rfl
  have hInt19 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13714868414647768027275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17099783239191180173651416309169067740356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903269525265875329 : Int) * (1524777537819462322804 : Int) * (17099783239191180173651416309169067740356875 : Int) = (1377285082722255997594125235778617702516 : Int) * 1246806219513433457025 * 13714868414647768027275 := rfl
  have hBridge23 : ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH4) = N3.frac (1377285082722255997594125235778617702516) (17099783239191180173651416309169067740356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17099783239191180173651416309169067740356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17099783239191180173651416309169067740356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17099783239191180173651416309169067740356875 + (1377285082722255997594125235778617702516 : Int) * 7) * (17099783239191180173651416309169067740356875 : Int) = (2444203462110033709376367883688502580610641 : Int) * 7 * 17099783239191180173651416309169067740356875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH4)) = N3.frac (2444203462110033709376367883688502580610641) (17099783239191180173651416309169067740356875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17099783239191180173651416309169067740356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17099783239191180173651416309169067740356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2444203462110033709376367883688502580610641 : Int) * 17099783239191180173651416309169067740356875 = (2444203462110033709376367883688502580610641 : Int) * 17099783239191180173651416309169067740356875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH4)) = q11EdgeS000G028082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 3 2 q11EdgeS000G028082F00LogH4 q11EdgeS000G028082F00LogH3 q11EdgeS000G028082F00LogH4_exact hBridge32
theorem q11EdgeS000G028082F00LogH2_exact : hsum (q11EdgeS000G028082F00LogY ^ 2) 2 4 = q11EdgeS000G028082F00LogH2 := by
  have hBridge1 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt2 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge6 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge8 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F00LogH2 = N3.frac (4266230993491899097712867002886707475972524099169844815891935264) (21320116094955128793334165893877506874013369684533460438475796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F00LogH3 = N3.frac (2444203462110033709376367883688502580610641) (17099783239191180173651416309169067740356875) := rfl
  have hInt19 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17099783239191180173651416309169067740356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21320116094955128793334165893877506874013369684533460438475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903269525265875329 : Int) * (2444203462110033709376367883688502580610641 : Int) * (21320116094955128793334165893877506874013369684533460438475796875 : Int) = (2207774500873339046033824111206101169850162263152728196775889 : Int) * 1246806219513433457025 * 17099783239191180173651416309169067740356875 := rfl
  have hBridge23 : ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH3) = N3.frac (2207774500873339046033824111206101169850162263152728196775889) (21320116094955128793334165893877506874013369684533460438475796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21320116094955128793334165893877506874013369684533460438475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21320116094955128793334165893877506874013369684533460438475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21320116094955128793334165893877506874013369684533460438475796875 + (2207774500873339046033824111206101169850162263152728196775889 : Int) * 5) * (21320116094955128793334165893877506874013369684533460438475796875 : Int) = (4266230993491899097712867002886707475972524099169844815891935264 : Int) * 5 * 21320116094955128793334165893877506874013369684533460438475796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH3)) = N3.frac (4266230993491899097712867002886707475972524099169844815891935264) (21320116094955128793334165893877506874013369684533460438475796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21320116094955128793334165893877506874013369684533460438475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21320116094955128793334165893877506874013369684533460438475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4266230993491899097712867002886707475972524099169844815891935264 : Int) * 21320116094955128793334165893877506874013369684533460438475796875 = (4266230993491899097712867002886707475972524099169844815891935264 : Int) * 21320116094955128793334165893877506874013369684533460438475796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH3)) = q11EdgeS000G028082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 2 3 q11EdgeS000G028082F00LogH3 q11EdgeS000G028082F00LogH2 q11EdgeS000G028082F00LogH3_exact hBridge32
theorem q11EdgeS000G028082F00LogH1_exact : hsum (q11EdgeS000G028082F00LogY ^ 2) 1 5 = q11EdgeS000G028082F00LogH1 := by
  have hBridge1 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt2 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge6 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge8 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F00LogH1 = N3.frac (8864538005757002663452376592255473916777060214067766526888147862582370354424409967481) (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F00LogH2 = N3.frac (4266230993491899097712867002886707475972524099169844815891935264) (21320116094955128793334165893877506874013369684533460438475796875) := rfl
  have hInt19 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21320116094955128793334165893877506874013369684533460438475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903269525265875329 : Int) * (4266230993491899097712867002886707475972524099169844815891935264 : Int) * (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 : Int) = (3853556444165991358323685495524861552561398056009153061001631934548242316762701856 : Int) * 1246806219513433457025 * 21320116094955128793334165893877506874013369684533460438475796875 := rfl
  have hBridge23 : ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH2) = N3.frac (3853556444165991358323685495524861552561398056009153061001631934548242316762701856) (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 + (3853556444165991358323685495524861552561398056009153061001631934548242316762701856 : Int) * 3) * (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 : Int) = (8864538005757002663452376592255473916777060214067766526888147862582370354424409967481 : Int) * 3 * 26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH2)) = N3.frac (8864538005757002663452376592255473916777060214067766526888147862582370354424409967481) (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8864538005757002663452376592255473916777060214067766526888147862582370354424409967481 : Int) * 26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 = (8864538005757002663452376592255473916777060214067766526888147862582370354424409967481 : Int) * 26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH2)) = q11EdgeS000G028082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 1 4 q11EdgeS000G028082F00LogH2 q11EdgeS000G028082F00LogH1 q11EdgeS000G028082F00LogH2_exact hBridge32
theorem q11EdgeS000G028082F00LogH0_exact : hsum (q11EdgeS000G028082F00LogY ^ 2) 0 6 = q11EdgeS000G028082F00LogH0 := by
  have hBridge1 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt2 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge6 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge8 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F00LogH0 = N3.frac (33150676508683782100169385116019139653620025528285310215446810523552755973122297114586098364134656481973124) (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F00LogH1 = N3.frac (8864538005757002663452376592255473916777060214067766526888147862582370354424409967481) (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875) := rfl
  have hInt19 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903269525265875329 : Int) * (8864538005757002663452376592255473916777060214067766526888147862582370354424409967481 : Int) * (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 : Int) = (8007067036161437019954010041806997505754927690131409292621234901596116602579752947314264922259890176249 : Int) * 1246806219513433457025 * 26582053347938510016282158720279847165673496448035272121481438691943466336322941796875 := rfl
  have hBridge23 : ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH1) = N3.frac (8007067036161437019954010041806997505754927690131409292621234901596116602579752947314264922259890176249) (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 + (8007067036161437019954010041806997505754927690131409292621234901596116602579752947314264922259890176249 : Int) * 1) * (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 : Int) = (33150676508683782100169385116019139653620025528285310215446810523552755973122297114586098364134656481973124 : Int) * 1 * 33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH1)) = N3.frac (33150676508683782100169385116019139653620025528285310215446810523552755973122297114586098364134656481973124) (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33150676508683782100169385116019139653620025528285310215446810523552755973122297114586098364134656481973124 : Int) * 33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 = (33150676508683782100169385116019139653620025528285310215446810523552755973122297114586098364134656481973124 : Int) * 33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F00LogY ^ 2) * q11EdgeS000G028082F00LogH1)) = q11EdgeS000G028082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 0 5 q11EdgeS000G028082F00LogH1 q11EdgeS000G028082F00LogH0 q11EdgeS000G028082F00LogH1_exact hBridge32
theorem q11EdgeS000G028082F00LogP0_exact : (q11EdgeS000G028082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F00LogP0 := by
  have hBridge1 : q11EdgeS000G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082F00LogP1_exact : (q11EdgeS000G028082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F00LogP1 := by
  have hBridge1 : q11EdgeS000G028082F00LogP1 = N3.frac (903269525265875329) (1246806219513433457025) := rfl
  have hBridge2 : q11EdgeS000G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt4 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge8 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge10 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (903269525265875329 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 1 * 1246806219513433457025 := rfl
  have hBridge15 : (q11EdgeS000G028082F00LogP0 * (q11EdgeS000G028082F00LogY ^ 2)) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (903269525265875329 : Int) * 1246806219513433457025 = (903269525265875329 : Int) * 1246806219513433457025 := rfl
  have hBridge19 : (q11EdgeS000G028082F00LogP0 * (q11EdgeS000G028082F00LogY ^ 2)) = q11EdgeS000G028082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 0 q11EdgeS000G028082F00LogP0 q11EdgeS000G028082F00LogP1 q11EdgeS000G028082F00LogP0_exact hBridge19
theorem q11EdgeS000G028082F00LogP2_exact : (q11EdgeS000G028082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F00LogP2 := by
  have hBridge1 : q11EdgeS000G028082F00LogP2 = N3.frac (815895835274039789340787140570858241) (1554525749017380015786492391742642521850625) := rfl
  have hBridge2 : q11EdgeS000G028082F00LogP1 = N3.frac (903269525265875329) (1246806219513433457025) := rfl
  have hBridge3 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt4 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge8 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge10 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge9.trans hBridge8
  have hInt11 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1554525749017380015786492391742642521850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (903269525265875329 : Int) * (903269525265875329 : Int) * (1554525749017380015786492391742642521850625 : Int) = (815895835274039789340787140570858241 : Int) * 1246806219513433457025 * 1246806219513433457025 := rfl
  have hBridge15 : (q11EdgeS000G028082F00LogP1 * (q11EdgeS000G028082F00LogY ^ 2)) = N3.frac (815895835274039789340787140570858241) (1554525749017380015786492391742642521850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1554525749017380015786492391742642521850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1554525749017380015786492391742642521850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (815895835274039789340787140570858241 : Int) * 1554525749017380015786492391742642521850625 = (815895835274039789340787140570858241 : Int) * 1554525749017380015786492391742642521850625 := rfl
  have hBridge19 : (q11EdgeS000G028082F00LogP1 * (q11EdgeS000G028082F00LogY ^ 2)) = q11EdgeS000G028082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 1 q11EdgeS000G028082F00LogP1 q11EdgeS000G028082F00LogP2 q11EdgeS000G028082F00LogP1_exact hBridge19
theorem q11EdgeS000G028082F00LogP3_exact : (q11EdgeS000G028082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F00LogP3 := by
  have hBridge1 : q11EdgeS000G028082F00LogP3 = N3.frac (736973843794386738982167997739619826308651707638236289) (1938192372268648072121287808534318806728488153139405494406890625) := rfl
  have hBridge2 : q11EdgeS000G028082F00LogP2 = N3.frac (815895835274039789340787140570858241) (1554525749017380015786492391742642521850625) := rfl
  have hBridge3 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt4 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge8 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge10 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge9.trans hBridge8
  have hInt11 : (1554525749017380015786492391742642521850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1938192372268648072121287808534318806728488153139405494406890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (815895835274039789340787140570858241 : Int) * (903269525265875329 : Int) * (1938192372268648072121287808534318806728488153139405494406890625 : Int) = (736973843794386738982167997739619826308651707638236289 : Int) * 1554525749017380015786492391742642521850625 * 1246806219513433457025 := rfl
  have hBridge15 : (q11EdgeS000G028082F00LogP2 * (q11EdgeS000G028082F00LogY ^ 2)) = N3.frac (736973843794386738982167997739619826308651707638236289) (1938192372268648072121287808534318806728488153139405494406890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1938192372268648072121287808534318806728488153139405494406890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1938192372268648072121287808534318806728488153139405494406890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (736973843794386738982167997739619826308651707638236289 : Int) * 1938192372268648072121287808534318806728488153139405494406890625 = (736973843794386738982167997739619826308651707638236289 : Int) * 1938192372268648072121287808534318806728488153139405494406890625 := rfl
  have hBridge19 : (q11EdgeS000G028082F00LogP2 * (q11EdgeS000G028082F00LogY ^ 2)) = q11EdgeS000G028082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 2 q11EdgeS000G028082F00LogP2 q11EdgeS000G028082F00LogP3 q11EdgeS000G028082F00LogP2_exact hBridge19
theorem q11EdgeS000G028082F00LogP4_exact : (q11EdgeS000G028082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F00LogP4 := by
  have hBridge1 : q11EdgeS000G028082F00LogP4 = N3.frac (665686014017523070569949053368588515722691009003564192917520611317614081) (2416550304358046365116559883661804287788499677094115647407403517449406030574812890625) := rfl
  have hBridge2 : q11EdgeS000G028082F00LogP3 = N3.frac (736973843794386738982167997739619826308651707638236289) (1938192372268648072121287808534318806728488153139405494406890625) := rfl
  have hBridge3 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt4 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge8 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge10 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge9.trans hBridge8
  have hInt11 : (1938192372268648072121287808534318806728488153139405494406890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2416550304358046365116559883661804287788499677094115647407403517449406030574812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (736973843794386738982167997739619826308651707638236289 : Int) * (903269525265875329 : Int) * (2416550304358046365116559883661804287788499677094115647407403517449406030574812890625 : Int) = (665686014017523070569949053368588515722691009003564192917520611317614081 : Int) * 1938192372268648072121287808534318806728488153139405494406890625 * 1246806219513433457025 := rfl
  have hBridge15 : (q11EdgeS000G028082F00LogP3 * (q11EdgeS000G028082F00LogY ^ 2)) = N3.frac (665686014017523070569949053368588515722691009003564192917520611317614081) (2416550304358046365116559883661804287788499677094115647407403517449406030574812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2416550304358046365116559883661804287788499677094115647407403517449406030574812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2416550304358046365116559883661804287788499677094115647407403517449406030574812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (665686014017523070569949053368588515722691009003564192917520611317614081 : Int) * 2416550304358046365116559883661804287788499677094115647407403517449406030574812890625 = (665686014017523070569949053368588515722691009003564192917520611317614081 : Int) * 2416550304358046365116559883661804287788499677094115647407403517449406030574812890625 := rfl
  have hBridge19 : (q11EdgeS000G028082F00LogP3 * (q11EdgeS000G028082F00LogY ^ 2)) = q11EdgeS000G028082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 3 q11EdgeS000G028082F00LogP3 q11EdgeS000G028082F00LogP4 q11EdgeS000G028082F00LogP3_exact hBridge19
theorem q11EdgeS000G028082F00LogP5_exact : (q11EdgeS000G028082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F00LogP5 := by
  have hBridge1 : q11EdgeS000G028082F00LogP5 = N3.frac (601293889857740893617866918863320020594902169307812296627781798727136157476533292280907649) (3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625) := rfl
  have hBridge2 : q11EdgeS000G028082F00LogP4 = N3.frac (665686014017523070569949053368588515722691009003564192917520611317614081) (2416550304358046365116559883661804287788499677094115647407403517449406030574812890625) := rfl
  have hBridge3 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt4 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge8 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge10 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge9.trans hBridge8
  have hInt11 : (2416550304358046365116559883661804287788499677094115647407403517449406030574812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (665686014017523070569949053368588515722691009003564192917520611317614081 : Int) * (903269525265875329 : Int) * (3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625 : Int) = (601293889857740893617866918863320020594902169307812296627781798727136157476533292280907649 : Int) * 2416550304358046365116559883661804287788499677094115647407403517449406030574812890625 * 1246806219513433457025 := rfl
  have hBridge15 : (q11EdgeS000G028082F00LogP4 * (q11EdgeS000G028082F00LogY ^ 2)) = N3.frac (601293889857740893617866918863320020594902169307812296627781798727136157476533292280907649) (3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601293889857740893617866918863320020594902169307812296627781798727136157476533292280907649 : Int) * 3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625 = (601293889857740893617866918863320020594902169307812296627781798727136157476533292280907649 : Int) * 3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625 := rfl
  have hBridge19 : (q11EdgeS000G028082F00LogP4 * (q11EdgeS000G028082F00LogY ^ 2)) = q11EdgeS000G028082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 4 q11EdgeS000G028082F00LogP4 q11EdgeS000G028082F00LogP5 q11EdgeS000G028082F00LogP4_exact hBridge19
theorem q11EdgeS000G028082F00LogP6_exact : (q11EdgeS000G028082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F00LogP6 := by
  have hBridge1 : q11EdgeS000G028082F00LogP6 = N3.frac (543130446437073145342902806602288982256749016400093581951663863776062957850942532662130717545736206596491521) (3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625) := rfl
  have hBridge2 : q11EdgeS000G028082F00LogP5 = N3.frac (601293889857740893617866918863320020594902169307812296627781798727136157476533292280907649) (3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625) := rfl
  have hBridge3 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hInt4 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge8 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge10 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge9.trans hBridge8
  have hInt11 : (3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601293889857740893617866918863320020594902169307812296627781798727136157476533292280907649 : Int) * (903269525265875329 : Int) * (3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625 : Int) = (543130446437073145342902806602288982256749016400093581951663863776062957850942532662130717545736206596491521 : Int) * 3012969949240692787559039191452484786919479145508652618741289935331923623319974305603525827201126962890625 * 1246806219513433457025 := rfl
  have hBridge15 : (q11EdgeS000G028082F00LogP5 * (q11EdgeS000G028082F00LogY ^ 2)) = N3.frac (543130446437073145342902806602288982256749016400093581951663863776062957850942532662130717545736206596491521) (3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (543130446437073145342902806602288982256749016400093581951663863776062957850942532662130717545736206596491521 : Int) * 3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625 = (543130446437073145342902806602288982256749016400093581951663863776062957850942532662130717545736206596491521 : Int) * 3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625 := rfl
  have hBridge19 : (q11EdgeS000G028082F00LogP5 * (q11EdgeS000G028082F00LogY ^ 2)) = q11EdgeS000G028082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00LogY ^ 2) 5 q11EdgeS000G028082F00LogP5 q11EdgeS000G028082F00LogP6 q11EdgeS000G028082F00LogP5_exact hBridge19
def q11EdgeS000G028082F00LogPositive : QI := ⟨((2345573183963 : Rat) / 1099511627776), ((2345573183965 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082F00LogPositive_exact : logPos q11EdgeS000G028082F00LogArgument q11EdgeS000G028082F00LogK = q11EdgeS000G028082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082F00LogArgument q11EdgeS000G028082F00LogK q11EdgeS000G028082F00LogDown q11EdgeS000G028082F00LogUp q11EdgeS000G028082F00LogY q11EdgeS000G028082F00LogH0 q11EdgeS000G028082F00LogP6 q11EdgeS000G028082F00LogPositive
    q11EdgeS000G028082F00LogDown_exact q11EdgeS000G028082F00LogUp_exact q11EdgeS000G028082F00LogY_exact q11EdgeS000G028082F00LogH0_exact q11EdgeS000G028082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F00LogDown = N3.frac (18130274111) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G028082F00LogUp = N3.frac (1160337543105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082F00LogY = N3.frac (950404927) (35310143295) := rfl
  have hBridge7 : q11EdgeS000G028082F00LogH0 = N3.frac (33150676508683782100169385116019139653620025528285310215446810523552755973122297114586098364134656481973124) (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875) := rfl
  have hBridge8 : q11EdgeS000G028082F00LogP6 = N3.frac (543130446437073145342902806602288982256749016400093581951663863776062957850942532662130717545736206596491521) (3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (18130274111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18130274110 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (35310143295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35310143294 rfl
  have hInt15 : (0 : Int) * 35310143295 ≤ (950404927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 950404927 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G028082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (950404927 : Int) * (33150676508683782100169385116019139653620025528285310215446810523552755973122297114586098364134656481973124 : Int) * (1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 : Int) = (31506566287236224792995391148825056953101545647948136690484080228019988821284110751260511450980217611919743731181948 : Int) * 35310143295 * 33142669441647620663149431105977332656114270600595178806154189288651159856519717361638784099212396591796875 := rfl
  have hBridge21 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0) = N3.frac (31506566287236224792995391148825056953101545647948136690484080228019988821284110751260511450980217611919743731181948) (1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (31506566287236224792995391148825056953101545647948136690484080228019988821284110751260511450980217611919743731181948 : Int) * (1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 : Int) = (63013132574472449585990782297650113906203091295896273380968160456039977642568221502521022901960435223839487462363896 : Int) * 1 * 1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) = N3.frac (63013132574472449585990782297650113906203091295896273380968160456039977642568221502521022901960435223839487462363896) (1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (132645719616025290959985148417626010434975841881698845604235945166491282916522553141857829272216969655814770993438294380137416722412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (950404927 : Int) * (543130446437073145342902806602288982256749016400093581951663863776062957850942532662130717545736206596491521 : Int) * (132645719616025290959985148417626010434975841881698845604235945166491282916522553141857829272216969655814770993438294380137416722412109375 : Int) = (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967 : Int) * 35310143295 * 3756589671920369672348143565290111078689006546035282681348176759544109998393665627911120865141676555629360863329747480712890625 := rfl
  have hBridge31 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) = N3.frac (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967) (132645719616025290959985148417626010434975841881698845604235945166491282916522553141857829272216969655814770993438294380137416722412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (35310143295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (950404927 : Int) * (950404927 : Int) * (1246806219513433457025 : Int) = (903269525265875329 : Int) * 35310143295 * 35310143295 := rfl
  have hBridge36 : (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) = N3.frac (903269525265875329) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G028082F00LogY ^ 2) = (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogY) := pow_two q11EdgeS000G028082F00LogY
  have hBridge38 : (q11EdgeS000G028082F00LogY ^ 2) = N3.frac (903269525265875329) (1246806219513433457025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1246806219513433457025 - (903269525265875329 : Int) * 1) * (1246806219513433457025 : Int) = (1245902949988167581696 : Int) * 1 * 1246806219513433457025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2)) = N3.frac (1245902949988167581696) (1246806219513433457025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (132645719616025290959985148417626010434975841881698845604235945166491282916522553141857829272216969655814770993438294380137416722412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1246806219513433457025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (132549622215875269771386453334893733180018715040929615445694545839957598394575026413460076101716533370828426625534108732542156800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1245902949988167581696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967 : Int) * 1246806219513433457025 * (132549622215875269771386453334893733180018715040929615445694545839957598394575026413460076101716533370828426625534108732542156800000000000 : Int) = (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967 : Int) * 132645719616025290959985148417626010434975841881698845604235945166491282916522553141857829272216969655814770993438294380137416722412109375 * (1245902949988167581696 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))) = N3.frac (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967) (132549622215875269771386453334893733180018715040929615445694545839957598394575026413460076101716533370828426625534108732542156800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132549622215875269771386453334893733180018715040929615445694545839957598394575026413460076101716533370828426625534108732542156800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (66274811107937634885693226667446866590009357520464807722847272919978799197287513206730038050858266685414213312767054366271078400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967 : Int) * (66274811107937634885693226667446866590009357520464807722847272919978799197287513206730038050858266685414213312767054366271078400000000000 : Int) = (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967 : Int) * 1 * 132549622215875269771386453334893733180018715040929615445694545839957598394575026413460076101716533370828426625534108732542156800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2)))) = N3.frac (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967) (66274811107937634885693226667446866590009357520464807722847272919978799197287513206730038050858266685414213312767054366271078400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G028082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G028082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G028082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G028082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160337543105 : Int) * 17179869184 - (18130274111 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge70 : (q11EdgeS000G028082F00LogUp - q11EdgeS000G028082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160337543104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18130274111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 17179869184 * (1160337543104 : Int) = (1 : Int) * 1099511627776 * (18130274111 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G028082F00LogUp - q11EdgeS000G028082F00LogDown) / q11EdgeS000G028082F00LogDown) = N3.frac (1) (1160337543104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (66274811107937634885693226667446866590009357520464807722847272919978799197287513206730038050858266685414213312767054366271078400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (243007640729104661247541831113971844163367644241704294983773334039922263723387548424676806186480311179852115480145866009660620800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((63013132574472449585990782297650113906203091295896273380968160456039977642568221502521022901960435223839487462363896 : Int) * 66274811107937634885693226667446866590009357520464807722847272919978799197287513206730038050858266685414213312767054366271078400000000000 - (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967 : Int) * 1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125) * (243007640729104661247541831113971844163367644241704294983773334039922263723387548424676806186480311179852115480145866009660620800000000000 : Int) = (13084707960421786979714893855213329057948042976568714797006983708476006246288977477309484093535478395524120629767256743711741198579020057 : Int) * 1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 * 66274811107937634885693226667446866590009357520464807722847272919978799197287513206730038050858266685414213312767054366271078400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))))) = N3.frac (13084707960421786979714893855213329057948042976568714797006983708476006246288977477309484093535478395524120629767256743711741198579020057) (243007640729104661247541831113971844163367644241704294983773334039922263723387548424676806186480311179852115480145866009660620800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G028082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (243007640729104661247541831113971844163367644241704294983773334039922263723387548424676806186480311179852115480145866009660620800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2373121491495162707495525694472381290657887150797893505700911465233615856673706527584734435414846788865743315235799472750592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13084707960421786979714893855213329057948042976568714797006983708476006246288977477309484093535478395524120629767256743711741198579020057 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 243007640729104661247541831113971844163367644241704294983773334039922263723387548424676806186480311179852115480145866009660620800000000000) * (2373121491495162707495525694472381290657887150797893505700911465233615856673706527584734435414846788865743315235799472750592000000000000000000000 : Int) = (5062547764044246800017018002150060505497582372269135052125208494391667786846386982070331463461072259081749937044939718749716355288140335273915217 : Int) * 243007640729104661247541831113971844163367644241704294983773334039922263723387548424676806186480311179852115480145866009660620800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))))) + ((q11EdgeS000G028082F00LogK : Rat) * L2.lo)) = N3.frac (5062547764044246800017018002150060505497582372269135052125208494391667786846386982070331463461072259081749937044939718749716355288140335273915217) (2373121491495162707495525694472381290657887150797893505700911465233615856673706527584734435414846788865743315235799472750592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (66274811107937634885693226667446866590009357520464807722847272919978799197287513206730038050858266685414213312767054366271078400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((63013132574472449585990782297650113906203091295896273380968160456039977642568221502521022901960435223839487462363896 : Int) * 66274811107937634885693226667446866590009357520464807722847272919978799197287513206730038050858266685414213312767054366271078400000000000 + (516193852297503912793281931876943578214629844189052743547939611980627059803729114635947460273513038591595442472123967 : Int) * 1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125) * (145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000 : Int) = (7850824776253072190100189263237014651059266286199780622348561539517435819384320779100449519257695141712641203063811416030064666024757489 : Int) * 1170272407163395126511609338349789947109277852801421475931451451646826571801662860032364802572757220296717277783203125 * 66274811107937634885693226667446866590009357520464807722847272919978799197287513206730038050858266685414213312767054366271078400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))))) = N3.frac (7850824776253072190100189263237014651059266286199780622348561539517435819384320779100449519257695141712641203063811416030064666024757489) (145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160337543104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7850824776253072190100189263237014651059266286199780622348561539517435819384320779100449519257695141712641203063811416030064666024757489 : Int) * 1160337543104 + (1 : Int) * 145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000) * (145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000 : Int) = (7850824776378729233004638718154343267872779946982378575247541720053376697450191915802247963814115949927428426106868119135989786024757489 : Int) * 145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000 * 1160337543104 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))))) + ((q11EdgeS000G028082F00LogUp - q11EdgeS000G028082F00LogDown) / q11EdgeS000G028082F00LogDown)) = N3.frac (7850824776378729233004638718154343267872779946982378575247541720053376697450191915802247963814115949927428426106868119135989786024757489) (145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G028082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7119364474485488122486577083417143871973661452393680517102734395700847570021119582754203306244540366597229945707398418251776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7850824776378729233004638718154343267872779946982378575247541720053376697450191915802247963814115949927428426106868119135989786024757489 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000) * (7119364474485488122486577083417143871973661452393680517102734395700847570021119582754203306244540366597229945707398418251776000000000000000000000 : Int) = (15187643292138875997981381943869065023492235859827243975542491364747407690648906914506327280148594047742191915596839597315197839045163584611657229 : Int) * 145804584437462796748525098668383106498020586545022576990264000423953358234032529054806083711888186707911269288087519605796372480000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))))) + ((q11EdgeS000G028082F00LogUp - q11EdgeS000G028082F00LogDown) / q11EdgeS000G028082F00LogDown)) + ((q11EdgeS000G028082F00LogK : Rat) * L2.hi)) = N3.frac (15187643292138875997981381943869065023492235859827243975542491364747407690648906914506327280148594047742191915596839597315197839045163584611657229) (7119364474485488122486577083417143871973661452393680517102734395700847570021119582754203306244540366597229945707398418251776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2373121491495162707495525694472381290657887150797893505700911465233615856673706527584734435414846788865743315235799472750592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345573183963 : Int) * 2373121491495162707495525694472381290657887150797893505700911465233615856673706527584734435414846788865743315235799472750592000000000000000000000 ≤ (5062547764044246800017018002150060505497582372269135052125208494391667786846386982070331463461072259081749937044939718749716355288140335273915217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706746741570759285448360921564479710918897845479602332780890649504670028984035956142457071684507078549816004893522507997029544944911076286267392 rfl
  have hInt114 : (5062547764044246800017018002150060505497582372269135052125208494391667786846386982070331463461072259081749937044939718749716355288140335273915217 : Int) * 1099511627776 < ((2345573183963 : Int)+1) * 2373121491495162707495525694472381290657887150797893505700911465233615856673706527584734435414846788865743315235799472750592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1666374749924403422047164772907901579738989305318291172920020815728945827689670571442277363730339710315927310342276964753562455055088923713732607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))))) + ((q11EdgeS000G028082F00LogK : Rat) * L2.lo))) = N3.frac (2345573183963) 1099511627776 := root129_rdn_cert (2345573183963 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7119364474485488122486577083417143871973661452393680517102734395700847570021119582754203306244540366597229945707398418251776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345573183965 : Int)-1) * 7119364474485488122486577083417143871973661452393680517102734395700847570021119582754203306244540366597229945707398418251776000000000000000000000 < (15187643292138875997981381943869065023492235859827243975542491364747407690648906914506327280148594047742191915596839597315197839045163584611657229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1747037017980716842783770422803652698314170007359540093191464953810800839185741815393101319653654576519345995289932434305398496562344682747592703 rfl
  have hInt118 : (15187643292138875997981381943869065023492235859827243975542491364747407690648906914506327280148594047742191915596839597315197839045163584611657229 : Int) * 1099511627776 ≤ (2345573183965 : Int) * 7119364474485488122486577083417143871973661452393680517102734395700847570021119582754203306244540366597229945707398418251776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5372327456504771279702806660613491173659491445034140423911269441890046730835377767361101986590885790077883950417465983946377503437655317252407296 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))))) + ((q11EdgeS000G028082F00LogUp - q11EdgeS000G028082F00LogDown) / q11EdgeS000G028082F00LogDown)) + ((q11EdgeS000G028082F00LogK : Rat) * L2.hi))) = N3.frac (2345573183965) 1099511627776 := root129_rup_cert (2345573183965 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G028082F00LogPositive.lo = N3.frac (2345573183963) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G028082F00LogPositive.hi = N3.frac (2345573183965) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345573183963 : Int) * 1099511627776 = (2345573183963 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))))) + ((q11EdgeS000G028082F00LogK : Rat) * L2.lo))) = q11EdgeS000G028082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345573183965 : Int) * 1099511627776 = (2345573183965 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082F00LogY * q11EdgeS000G028082F00LogP6) / ((1 : Rat) - (q11EdgeS000G028082F00LogY ^ 2))))) + ((q11EdgeS000G028082F00LogUp - q11EdgeS000G028082F00LogDown) / q11EdgeS000G028082F00LogDown)) + ((q11EdgeS000G028082F00LogK : Rat) * L2.hi))) = q11EdgeS000G028082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G028082F00LogValue : QI := ⟨((2345573183963 : Rat) / 1099511627776), ((2345573183965 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082F00LogValue_exact : logI q11EdgeS000G028082F00LogArgument = q11EdgeS000G028082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082F00LogArgument q11EdgeS000G028082F00LogK q11EdgeS000G028082F00LogPositive q11EdgeS000G028082F00LogValue q11EdgeS000G028082F00LogK_exact q11EdgeS000G028082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F00LogArgument = N3.frac (211265985842851094386150965281782317655478761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (211265985842851094386150965281782317655478761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211265985842851094386150965281782317655478760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F00LogPositive.lo = N3.frac (2345573183963) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082F00LogPositive.hi = N3.frac (2345573183965) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082F00LogValue.lo = N3.frac (2345573183963) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082F00LogValue.hi = N3.frac (2345573183965) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345573183963 : Int) * 1099511627776 = (2345573183963 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082F00LogPositive.lo = q11EdgeS000G028082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345573183965 : Int) * 1099511627776 = (2345573183965 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082F00LogPositive.hi = q11EdgeS000G028082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082F00AtanMagnitude : Rat := ((14532835983600387873069 : Rat) / 250328018050000000000)
def q11EdgeS000G028082F00AtanReduced : Rat := ((250328018050000000000 : Rat) / 14532835983600387873069)
def q11EdgeS000G028082F00AtanRatio : Rat := ((250328018050000000000 : Rat) / 14532835983600387873069)
def q11EdgeS000G028082F00AtanDown : Rat := ((9469540801 : Rat) / 549755813888)
def q11EdgeS000G028082F00AtanUp : Rat := ((18939081603 : Rat) / 1099511627776)
def q11EdgeS000G028082F00AtanIndex : Nat := 0
theorem q11EdgeS000G028082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082F00AtanArgument = q11EdgeS000G028082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082F00AtanArgument = N3.frac (14532835983600387873069) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (14532835983600387873069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532835983600387873069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082F00AtanMagnitude = N3.frac (14532835983600387873069) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532835983600387873069 : Int) * 250328018050000000000 = (14532835983600387873069 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082F00AtanArgument = q11EdgeS000G028082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082F00AtanMagnitude = q11EdgeS000G028082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G028082F00AtanMagnitude = N3.frac (14532835983600387873069) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (14532835983600387873069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14282507965550387873068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (14532835983600387873069 : Int) = (250328018050000000000 : Int) * 1 * (14532835983600387873069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082F00AtanMagnitude) = N3.frac (250328018050000000000) (14532835983600387873069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082F00AtanReduced = N3.frac (250328018050000000000) (14532835983600387873069) := rfl
  have hInt14 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 14532835983600387873069 = (250328018050000000000 : Int) * 14532835983600387873069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082F00AtanMagnitude) = q11EdgeS000G028082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082F00AtanIndex_exact : atIdx q11EdgeS000G028082F00AtanReduced = q11EdgeS000G028082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G028082F00AtanReduced = N3.frac (250328018050000000000) (14532835983600387873069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532835983600387873069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532835983600387873068 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 14532835983600387873069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12530211839200387873068 rfl
  have hBridge13 : q11EdgeS000G028082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082F00AtanIndex]
theorem q11EdgeS000G028082F00AtanRatio_exact : (q11EdgeS000G028082F00AtanReduced - (q11EdgeS000G028082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082F00AtanReduced * ((q11EdgeS000G028082F00AtanIndex : Rat) / 4)) = q11EdgeS000G028082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G028082F00AtanReduced = N3.frac (250328018050000000000) (14532835983600387873069) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 14532835983600387873069) * (14532835983600387873069 : Int) = (250328018050000000000 : Int) * 14532835983600387873069 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082F00AtanReduced - ((q11EdgeS000G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (14532835983600387873069) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532835983600387873069 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082F00AtanReduced * ((q11EdgeS000G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082F00AtanReduced * ((q11EdgeS000G028082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (14532835983600387873069 : Int) = (250328018050000000000 : Int) * 14532835983600387873069 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F00AtanReduced - ((q11EdgeS000G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F00AtanReduced * ((q11EdgeS000G028082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (14532835983600387873069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082F00AtanRatio = N3.frac (250328018050000000000) (14532835983600387873069) := rfl
  have hInt35 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532835983600387873069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 14532835983600387873069 = (250328018050000000000 : Int) * 14532835983600387873069 := rfl
  have hBridge38 : ((q11EdgeS000G028082F00AtanReduced - ((q11EdgeS000G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F00AtanReduced * ((q11EdgeS000G028082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082F00AtanDown_exact : rdn q11EdgeS000G028082F00AtanRatio = q11EdgeS000G028082F00AtanDown := by
  have hBridge1 : q11EdgeS000G028082F00AtanRatio = N3.frac (250328018050000000000) (14532835983600387873069) := rfl
  have hInt2 : 0 < (14532835983600387873069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18939081602 : Int) * 14532835983600387873069 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2205729669894990823462 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((18939081602 : Int)+1) * 14532835983600387873069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12327106313705397049606 rfl
  have hBridge5 : (rdn q11EdgeS000G028082F00AtanRatio) = N3.frac (18939081602) 1099511627776 := root129_rdn_cert (18939081602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18939081602 : Int) * 549755813888 = (9469540801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082F00AtanRatio) = q11EdgeS000G028082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082F00AtanUp_exact : rup q11EdgeS000G028082F00AtanRatio = q11EdgeS000G028082F00AtanUp := by
  have hBridge1 : q11EdgeS000G028082F00AtanRatio = N3.frac (250328018050000000000) (14532835983600387873069) := rfl
  have hInt2 : 0 < (14532835983600387873069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18939081603 : Int)-1) * 14532835983600387873069 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2205729669894990823461 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (18939081603 : Int) * 14532835983600387873069 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12327106313705397049607 rfl
  have hBridge5 : (rup q11EdgeS000G028082F00AtanRatio) = N3.frac (18939081603) 1099511627776 := root129_rup_cert (18939081603 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F00AtanUp = N3.frac (18939081603) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18939081603 : Int) * 1099511627776 = (18939081603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082F00AtanRatio) = q11EdgeS000G028082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082F00AtanH0 : Rat := ((1248132125620274010152074168281114162874907635757304784967698458443327039227121227463171744281285734915467826734129343571 : Rat) / (495 * 2 ^ 390))
def q11EdgeS000G028082F00AtanH1 : Rat := ((1376465363833403757156669074546075433860573317106385535451775434591850988171521134031946644452909 : Rat) / (495 * 2 ^ 312))
def q11EdgeS000G028082F00AtanH2 : Rat := ((2732512465931509952488702284704951367435466300035381818550314537657493331 : Rat) / (495 * 2 ^ 234))
def q11EdgeS000G028082F00AtanH3 : Rat := ((9040955052025899316480049590975379743137438136639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G028082F00AtanH4 : Rat := ((3323738954113393996947575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G028082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F00AtanP1 : Rat := ((89672202981803721601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G028082F00AtanP2 : Rat := ((8041103987609808259451818553573914003201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G028082F00AtanP3 : Rat := ((721063508974738044238783024383251478471918286176670026844801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G028082F00AtanP4 : Rat := ((64659353339554359422138963324383202432951137182343068272392803659376197438246401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G028082F00AtanP5 : Rat := ((5798146657336686853171166310794296037641960966066762610431311888070401808780355979231080877044208001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G028082F00AtanP6 : Rat := ((519932583974962132069866409311721427338782795545059143132564712703310216706391905557512748275313250247514705983340729601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G028082F00AtanH6_exact : hsum (-q11EdgeS000G028082F00AtanDown ^ 2) 6 0 = q11EdgeS000G028082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge8 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (-89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082F00AtanH5_exact : hsum (-q11EdgeS000G028082F00AtanDown ^ 2) 5 1 = q11EdgeS000G028082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge8 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (-89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-89672202981803721601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH6)) = q11EdgeS000G028082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F00AtanDown ^ 2) 5 0 q11EdgeS000G028082F00AtanH6 q11EdgeS000G028082F00AtanH5 q11EdgeS000G028082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6cb15ad083a902b6 : q11EdgeS000G028082F00AtanH4 = N3.frac (3323738954113393996947575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanH4_exact : hsum (-q11EdgeS000G028082F00AtanDown ^ 2) 4 2 = q11EdgeS000G028082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge8 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (-89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F00AtanH4 = N3.frac (3323738954113393996947575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6cb15ad083a902b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-89672202981803721601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-89672202981803721601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH5) = N3.frac (-89672202981803721601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-89672202981803721601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323738954113393996947575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH5)) = N3.frac (3323738954113393996947575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323738954113393996947575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323738954113393996947575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH5)) = q11EdgeS000G028082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F00AtanDown ^ 2) 4 1 q11EdgeS000G028082F00AtanH5 q11EdgeS000G028082F00AtanH4 q11EdgeS000G028082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c876af88536ecf80 : q11EdgeS000G028082F00AtanH3 = N3.frac (9040955052025899316480049590975379743137438136639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanH3_exact : hsum (-q11EdgeS000G028082F00AtanDown ^ 2) 3 3 = q11EdgeS000G028082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge8 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (-89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F00AtanH3 = N3.frac (9040955052025899316480049590975379743137438136639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c876af88536ecf80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F00AtanH4 = N3.frac (3323738954113393996947575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6cb15ad083a902b6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-89672202981803721601 : Int) * (3323738954113393996947575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-298046994151784272178615922374491569092067575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH4) = N3.frac (-298046994151784272178615922374491569092067575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-298046994151784272178615922374491569092067575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040955052025899316480049590975379743137438136639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH4)) = N3.frac (9040955052025899316480049590975379743137438136639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040955052025899316480049590975379743137438136639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040955052025899316480049590975379743137438136639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH4)) = q11EdgeS000G028082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F00AtanDown ^ 2) 3 2 q11EdgeS000G028082F00AtanH4 q11EdgeS000G028082F00AtanH3 q11EdgeS000G028082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cb32e6900aa20538 : q11EdgeS000G028082F00AtanH2 = N3.frac (2732512465931509952488702284704951367435466300035381818550314537657493331) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanH2_exact : hsum (-q11EdgeS000G028082F00AtanDown ^ 2) 2 4 = q11EdgeS000G028082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge8 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (-89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F00AtanH2 = N3.frac (2732512465931509952488702284704951367435466300035381818550314537657493331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb32e6900aa20538
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F00AtanH3 = N3.frac (9040955052025899316480049590975379743137438136639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c876af88536ecf80
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-89672202981803721601 : Int) * (9040955052025899316480049590975379743137438136639 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-115817479510661467092207351350142347034570588818251458809010993405577 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH3) = N3.frac (-115817479510661467092207351350142347034570588818251458809010993405577) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-115817479510661467092207351350142347034570588818251458809010993405577 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732512465931509952488702284704951367435466300035381818550314537657493331 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH3)) = N3.frac (2732512465931509952488702284704951367435466300035381818550314537657493331) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732512465931509952488702284704951367435466300035381818550314537657493331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732512465931509952488702284704951367435466300035381818550314537657493331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH3)) = q11EdgeS000G028082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F00AtanDown ^ 2) 2 3 q11EdgeS000G028082F00AtanH3 q11EdgeS000G028082F00AtanH2 q11EdgeS000G028082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b8d58fd00d56db05 : q11EdgeS000G028082F00AtanH1 = N3.frac (1376465363833403757156669074546075433860573317106385535451775434591850988171521134031946644452909) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanH1_exact : hsum (-q11EdgeS000G028082F00AtanDown ^ 2) 1 5 = q11EdgeS000G028082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge8 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (-89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F00AtanH1 = N3.frac (1376465363833403757156669074546075433860573317106385535451775434591850988171521134031946644452909) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8d58fd00d56db05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F00AtanH2 = N3.frac (2732512465931509952488702284704951367435466300035381818550314537657493331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb32e6900aa20538
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-89672202981803721601 : Int) * (2732512465931509952488702284704951367435466300035381818550314537657493331 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-245030412495319386997259508518702504451082068800820178153726699814069460532345475040638142931 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH2) = N3.frac (-245030412495319386997259508518702504451082068800820178153726699814069460532345475040638142931) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-245030412495319386997259508518702504451082068800820178153726699814069460532345475040638142931 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376465363833403757156669074546075433860573317106385535451775434591850988171521134031946644452909 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH2)) = N3.frac (1376465363833403757156669074546075433860573317106385535451775434591850988171521134031946644452909) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376465363833403757156669074546075433860573317106385535451775434591850988171521134031946644452909 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376465363833403757156669074546075433860573317106385535451775434591850988171521134031946644452909 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH2)) = q11EdgeS000G028082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F00AtanDown ^ 2) 1 4 q11EdgeS000G028082F00AtanH2 q11EdgeS000G028082F00AtanH1 q11EdgeS000G028082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eae696a53c56c50a : q11EdgeS000G028082F00AtanH0 = N3.frac (1248132125620274010152074168281114162874907635757304784967698458443327039227121227463171744281285734915467826734129343571) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanH0_exact : hsum (-q11EdgeS000G028082F00AtanDown ^ 2) 0 6 = q11EdgeS000G028082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge8 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (-89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F00AtanH0 = N3.frac (1248132125620274010152074168281114162874907635757304784967698458443327039227121227463171744281285734915467826734129343571) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eae696a53c56c50a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F00AtanH1 = N3.frac (1376465363833403757156669074546075433860573317106385535451775434591850988171521134031946644452909) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8d58fd00d56db05
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-89672202981803721601 : Int) * (1376465363833403757156669074546075433860573317106385535451775434591850988171521134031946644452909 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-123430681503091292925822091435522470018504331040565472903476603177426493910404706432210673468392585286147998790587309 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH1) = N3.frac (-123430681503091292925822091435522470018504331040565472903476603177426493910404706432210673468392585286147998790587309) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-123430681503091292925822091435522470018504331040565472903476603177426493910404706432210673468392585286147998790587309 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248132125620274010152074168281114162874907635757304784967698458443327039227121227463171744281285734915467826734129343571 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH1)) = N3.frac (1248132125620274010152074168281114162874907635757304784967698458443327039227121227463171744281285734915467826734129343571) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248132125620274010152074168281114162874907635757304784967698458443327039227121227463171744281285734915467826734129343571 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248132125620274010152074168281114162874907635757304784967698458443327039227121227463171744281285734915467826734129343571 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F00AtanDown ^ 2)) * q11EdgeS000G028082F00AtanH1)) = q11EdgeS000G028082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F00AtanDown ^ 2) 0 5 q11EdgeS000G028082F00AtanH1 q11EdgeS000G028082F00AtanH0 q11EdgeS000G028082F00AtanH1_exact hBridge33
theorem q11EdgeS000G028082F00AtanP0_exact : (q11EdgeS000G028082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fea560c11f520712 : q11EdgeS000G028082F00AtanP1 = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanP1_exact : (q11EdgeS000G028082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G028082F00AtanP1 = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fea560c11f520712
  have hBridge2 : q11EdgeS000G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge10 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (89672202981803721601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F00AtanP0 * (q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89672202981803721601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (89672202981803721601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F00AtanP0 * (q11EdgeS000G028082F00AtanDown ^ 2)) = q11EdgeS000G028082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00AtanDown ^ 2) 0 q11EdgeS000G028082F00AtanP0 q11EdgeS000G028082F00AtanP1 q11EdgeS000G028082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a32e126cdbc50037 : q11EdgeS000G028082F00AtanP2 = N3.frac (8041103987609808259451818553573914003201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanP2_exact : (q11EdgeS000G028082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G028082F00AtanP2 = N3.frac (8041103987609808259451818553573914003201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a32e126cdbc50037
  have hBridge2 : q11EdgeS000G028082F00AtanP1 = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fea560c11f520712
  have hBridge3 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge10 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89672202981803721601 : Int) * (89672202981803721601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8041103987609808259451818553573914003201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F00AtanP1 * (q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (8041103987609808259451818553573914003201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8041103987609808259451818553573914003201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8041103987609808259451818553573914003201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F00AtanP1 * (q11EdgeS000G028082F00AtanDown ^ 2)) = q11EdgeS000G028082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00AtanDown ^ 2) 1 q11EdgeS000G028082F00AtanP1 q11EdgeS000G028082F00AtanP2 q11EdgeS000G028082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7364ed03fac8d907 : q11EdgeS000G028082F00AtanP3 = N3.frac (721063508974738044238783024383251478471918286176670026844801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanP3_exact : (q11EdgeS000G028082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G028082F00AtanP3 = N3.frac (721063508974738044238783024383251478471918286176670026844801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7364ed03fac8d907
  have hBridge2 : q11EdgeS000G028082F00AtanP2 = N3.frac (8041103987609808259451818553573914003201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a32e126cdbc50037
  have hBridge3 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge10 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8041103987609808259451818553573914003201 : Int) * (89672202981803721601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (721063508974738044238783024383251478471918286176670026844801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F00AtanP2 * (q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (721063508974738044238783024383251478471918286176670026844801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (721063508974738044238783024383251478471918286176670026844801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (721063508974738044238783024383251478471918286176670026844801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F00AtanP2 * (q11EdgeS000G028082F00AtanDown ^ 2)) = q11EdgeS000G028082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00AtanDown ^ 2) 2 q11EdgeS000G028082F00AtanP2 q11EdgeS000G028082F00AtanP3 q11EdgeS000G028082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3858c50dd495caec : q11EdgeS000G028082F00AtanP4 = N3.frac (64659353339554359422138963324383202432951137182343068272392803659376197438246401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanP4_exact : (q11EdgeS000G028082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G028082F00AtanP4 = N3.frac (64659353339554359422138963324383202432951137182343068272392803659376197438246401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3858c50dd495caec
  have hBridge2 : q11EdgeS000G028082F00AtanP3 = N3.frac (721063508974738044238783024383251478471918286176670026844801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7364ed03fac8d907
  have hBridge3 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge10 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (721063508974738044238783024383251478471918286176670026844801 : Int) * (89672202981803721601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (64659353339554359422138963324383202432951137182343068272392803659376197438246401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F00AtanP3 * (q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (64659353339554359422138963324383202432951137182343068272392803659376197438246401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64659353339554359422138963324383202432951137182343068272392803659376197438246401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (64659353339554359422138963324383202432951137182343068272392803659376197438246401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F00AtanP3 * (q11EdgeS000G028082F00AtanDown ^ 2)) = q11EdgeS000G028082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00AtanDown ^ 2) 3 q11EdgeS000G028082F00AtanP3 q11EdgeS000G028082F00AtanP4 q11EdgeS000G028082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0797225fcae21ad5 : q11EdgeS000G028082F00AtanP5 = N3.frac (5798146657336686853171166310794296037641960966066762610431311888070401808780355979231080877044208001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanP5_exact : (q11EdgeS000G028082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G028082F00AtanP5 = N3.frac (5798146657336686853171166310794296037641960966066762610431311888070401808780355979231080877044208001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0797225fcae21ad5
  have hBridge2 : q11EdgeS000G028082F00AtanP4 = N3.frac (64659353339554359422138963324383202432951137182343068272392803659376197438246401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3858c50dd495caec
  have hBridge3 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge10 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64659353339554359422138963324383202432951137182343068272392803659376197438246401 : Int) * (89672202981803721601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5798146657336686853171166310794296037641960966066762610431311888070401808780355979231080877044208001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F00AtanP4 * (q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (5798146657336686853171166310794296037641960966066762610431311888070401808780355979231080877044208001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5798146657336686853171166310794296037641960966066762610431311888070401808780355979231080877044208001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5798146657336686853171166310794296037641960966066762610431311888070401808780355979231080877044208001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F00AtanP4 * (q11EdgeS000G028082F00AtanDown ^ 2)) = q11EdgeS000G028082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00AtanDown ^ 2) 4 q11EdgeS000G028082F00AtanP4 q11EdgeS000G028082F00AtanP5 q11EdgeS000G028082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aea7330a1d5bbadb : q11EdgeS000G028082F00AtanP6 = N3.frac (519932583974962132069866409311721427338782795545059143132564712703310216706391905557512748275313250247514705983340729601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanP6_exact : (q11EdgeS000G028082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G028082F00AtanP6 = N3.frac (519932583974962132069866409311721427338782795545059143132564712703310216706391905557512748275313250247514705983340729601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aea7330a1d5bbadb
  have hBridge2 : q11EdgeS000G028082F00AtanP5 = N3.frac (5798146657336686853171166310794296037641960966066762610431311888070401808780355979231080877044208001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0797225fcae21ad5
  have hBridge3 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9469540801 : Int) * (9469540801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (89672202981803721601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F00AtanDown ^ 2) = (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanDown) := pow_two q11EdgeS000G028082F00AtanDown
  have hBridge10 : (q11EdgeS000G028082F00AtanDown ^ 2) = N3.frac (89672202981803721601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5798146657336686853171166310794296037641960966066762610431311888070401808780355979231080877044208001 : Int) * (89672202981803721601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (519932583974962132069866409311721427338782795545059143132564712703310216706391905557512748275313250247514705983340729601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F00AtanP5 * (q11EdgeS000G028082F00AtanDown ^ 2)) = N3.frac (519932583974962132069866409311721427338782795545059143132564712703310216706391905557512748275313250247514705983340729601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (519932583974962132069866409311721427338782795545059143132564712703310216706391905557512748275313250247514705983340729601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (519932583974962132069866409311721427338782795545059143132564712703310216706391905557512748275313250247514705983340729601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F00AtanP5 * (q11EdgeS000G028082F00AtanDown ^ 2)) = q11EdgeS000G028082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F00AtanDown ^ 2) 5 q11EdgeS000G028082F00AtanP5 q11EdgeS000G028082F00AtanP6 q11EdgeS000G028082F00AtanP5_exact hBridge19
def q11EdgeS000G028082F00AtanSeries : QI := ⟨((46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Rat) / (6435 * 2 ^ 507)), ((46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G028082F00AtanShifted : QI := ⟨((46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Rat) / (6435 * 2 ^ 507)), ((46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G028082F00AtanPositive : QI := ⟨((79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853 : Rat) / (122737884521484375 * 2 ^ 507)), ((79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS000G028082F00AtanValue : QI := ⟨((213521452165 : Rat) / 137438953472), ((854085808661 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fe70c907a47618a1 : q11EdgeS000G028082F00AtanSeries.lo = N3.frac (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c67635b30acd3c3 : q11EdgeS000G028082F00AtanSeries.hi = N3.frac (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanSeries_exact : atser q11EdgeS000G028082F00AtanRatio = q11EdgeS000G028082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082F00AtanRatio q11EdgeS000G028082F00AtanDown q11EdgeS000G028082F00AtanUp q11EdgeS000G028082F00AtanH0 q11EdgeS000G028082F00AtanP6 q11EdgeS000G028082F00AtanSeries
    q11EdgeS000G028082F00AtanDown_exact q11EdgeS000G028082F00AtanUp_exact q11EdgeS000G028082F00AtanH0_exact q11EdgeS000G028082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F00AtanDown = N3.frac (9469540801) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G028082F00AtanUp = N3.frac (18939081603) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082F00AtanH0 = N3.frac (1248132125620274010152074168281114162874907635757304784967698458443327039227121227463171744281285734915467826734129343571) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eae696a53c56c50a
  have hBridge7 : q11EdgeS000G028082F00AtanP6 = N3.frac (519932583974962132069866409311721427338782795545059143132564712703310216706391905557512748275313250247514705983340729601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aea7330a1d5bbadb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9469540801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9469540801 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (9469540801 : Int) * (1248132125620274010152074168281114162874907635757304784967698458443327039227121227463171744281285734915467826734129343571 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (11819238088600042171934954551316150603082897315910244195044152019293888344147751969235706557341973687521292871261636398156931540371 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanH0) = N3.frac (11819238088600042171934954551316150603082897315910244195044152019293888344147751969235706557341973687521292871261636398156931540371) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9469540801 : Int) * (519932583974962132069866409311721427338782795545059143132564712703310216706391905557512748275313250247514705983340729601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4923522817720262672065550545596712383730560532090778589851920498716839104861329987173005621870721204274763857156763865241777950401 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanP6) = N3.frac (4923522817720262672065550545596712383730560532090778589851920498716839104861329987173005621870721204274763857156763865241777950401) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4923522817720262672065550545596712383730560532090778589851920498716839104861329987173005621870721204274763857156763865241777950401 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4923522817720262672065550545596712383730560532090778589851920498716839104861329987173005621870721204274763857156763865241777950401 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanP6) / (13 : Rat)) = N3.frac (4923522817720262672065550545596712383730560532090778589851920498716839104861329987173005621870721204274763857156763865241777950401) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((11819238088600042171934954551316150603082897315910244195044152019293888344147751969235706557341973687521292871261636398156931540371 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4923522817720262672065550545596712383730560532090778589851920498716839104861329987173005621870721204274763857156763865241777950401 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanH0) - ((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanP6) / (13 : Rat))) = N3.frac (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((11819238088600042171934954551316150603082897315910244195044152019293888344147751969235706557341973687521292871261636398156931540371 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4923522817720262672065550545596712383730560532090778589851920498716839104861329987173005621870721204274763857156763865241777950401 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (46437891803814059569129845609356653996077318376345275125111170359761002806810679842415652357368003907584364616869074737055530709078265224819889860858300207 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanH0) + ((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanP6) / (13 : Rat))) = N3.frac (46437891803814059569129845609356653996077318376345275125111170359761002806810679842415652357368003907584364616869074737055530709078265224819889860858300207) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18939081603 : Int) * 549755813888 - (9469540801 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G028082F00AtanUp - q11EdgeS000G028082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((46437891803814059569129845609356653996077318376345275125111170359761002806810679842415652357368003907584364616869074737055530709078265224819889860858300207 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanH0) + ((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F00AtanUp - q11EdgeS000G028082F00AtanDown)) = N3.frac (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082F00AtanSeries.lo = N3.frac (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe70c907a47618a1
  have hBridge52 : q11EdgeS000G028082F00AtanSeries.hi = N3.frac (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c67635b30acd3c3
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanH0) - ((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanP6) / (13 : Rat))) = q11EdgeS000G028082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanH0) + ((q11EdgeS000G028082F00AtanDown * q11EdgeS000G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F00AtanUp - q11EdgeS000G028082F00AtanDown)) = q11EdgeS000G028082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c315be096679e285 : q11EdgeS000G028082F00AtanShifted.lo = N3.frac (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e210ff7f23663160 : q11EdgeS000G028082F00AtanShifted.hi = N3.frac (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanShifted_exact : atanS q11EdgeS000G028082F00AtanReduced = q11EdgeS000G028082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082F00AtanReduced q11EdgeS000G028082F00AtanRatio q11EdgeS000G028082F00AtanIndex q11EdgeS000G028082F00AtanSeries q11EdgeS000G028082F00AtanShifted
    q11EdgeS000G028082F00AtanIndex_exact q11EdgeS000G028082F00AtanRatio_exact q11EdgeS000G028082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F00AtanSeries.lo = N3.frac (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe70c907a47618a1
  have hBridge5 : q11EdgeS000G028082F00AtanSeries.hi = N3.frac (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c67635b30acd3c3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082F00AtanSeries.lo) = N3.frac (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082F00AtanSeries.hi) = N3.frac (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082F00AtanShifted.lo = N3.frac (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c315be096679e285
  have hBridge17 : q11EdgeS000G028082F00AtanShifted.hi = N3.frac (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e210ff7f23663160
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082F00AtanSeries.lo) = q11EdgeS000G028082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082F00AtanSeries.hi) = q11EdgeS000G028082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eb79b3edcb0cdc42 : q11EdgeS000G028082F00AtanPositive.lo = N3.frac (79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fba688fb4e9fb4d : q11EdgeS000G028082F00AtanPositive.hi = N3.frac (79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F00AtanPositive_exact : atanP q11EdgeS000G028082F00AtanMagnitude = q11EdgeS000G028082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082F00AtanMagnitude q11EdgeS000G028082F00AtanReduced q11EdgeS000G028082F00AtanShifted q11EdgeS000G028082F00AtanPositive
    q11EdgeS000G028082F00AtanReduced_exact q11EdgeS000G028082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F00AtanMagnitude = N3.frac (14532835983600387873069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (14532835983600387873069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14282507965550387873068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082F00AtanShifted.lo = N3.frac (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c315be096679e285
  have hBridge24 : q11EdgeS000G028082F00AtanShifted.hi = N3.frac (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e210ff7f23663160
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (46437891806266263172802136870213658167673879066957119491328100212761329349192182178756618149051862522478599337866814764126606346081708550441987042980611887 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F00AtanShifted.hi) = N3.frac (79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (46437891803814059569124971321767110936031973481305134379851277104834232936006726441121922686654191190897063341303422723063298692859680028593300500687403217 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F00AtanShifted.lo) = N3.frac (79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082F00AtanPositive.lo = N3.frac (79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb79b3edcb0cdc42
  have hBridge46 : q11EdgeS000G028082F00AtanPositive.hi = N3.frac (79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fba688fb4e9fb4d
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F00AtanShifted.hi) = q11EdgeS000G028082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F00AtanShifted.lo) = q11EdgeS000G028082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082F00AtanValue_exact : atanI q11EdgeS000G028082F00AtanArgument = q11EdgeS000G028082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082F00AtanArgument q11EdgeS000G028082F00AtanMagnitude q11EdgeS000G028082F00AtanPositive q11EdgeS000G028082F00AtanValue
    q11EdgeS000G028082F00AtanMagnitude_exact q11EdgeS000G028082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F00AtanArgument = N3.frac (14532835983600387873069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (14532835983600387873069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532835983600387873069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F00AtanPositive.lo = N3.frac (79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb79b3edcb0cdc42
  have hBridge10 : q11EdgeS000G028082F00AtanPositive.hi = N3.frac (79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fba688fb4e9fb4d
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1708171617320 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17262101085355238838021271014535979386137773433080784950260241882092468033567218707368392516994167438829071010657494803819943893702066315097387549059815106028751896444928 rfl
  have hInt13 : (79894725717232764729515579456809491886945334430051983854176833770347651486838402993577464746781738205625251066786041961387108806517151757016860195791415746674294328027853 : Int) * 1099511627776 < ((1708171617320 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34164335833130290784866609110184725068242332929924883800533166207992055843054072212245482102432573897269453921864109339110507878448257181724314294293784893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS000G028082F00AtanPositive.lo) = N3.frac (1708171617320) 1099511627776 := root129_rdn_cert (1708171617320 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1708171617322 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17262101368177286892510155590952733268738084135137964944923984743556575970964106836385597031871736126380997927320839664935075365472741567488887451561663887170034410192895 rfl
  have hInt17 : (79894725717279536801681226914466467021014857784259342585636753541739536375338491550019760067092534619398078130247315073147696868291080817348072180266585559310685552088371 : Int) * 1099511627776 ≤ (1708171617322 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34164335550308242730377724533767971185642022227867703805869423346527947905657184083228277587555005209717527005200764477995376406677581929332814391791936112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS000G028082F00AtanPositive.hi) = N3.frac (1708171617322) 1099511627776 := root129_rup_cert (1708171617322 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082F00AtanValue.lo = N3.frac (213521452165) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G028082F00AtanValue.hi = N3.frac (854085808661) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708171617320 : Int) * 137438953472 = (213521452165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082F00AtanPositive.lo) = q11EdgeS000G028082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708171617322 : Int) * 549755813888 = (854085808661 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082F00AtanPositive.hi) = q11EdgeS000G028082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082F00 : EV := ⟨⟨((149178321233 : Rat) / 549755813888), ((149178321235 : Rat) / 549755813888)⟩, ⟨((2345573183963 : Rat) / 2199023255552), ((2345573183965 : Rat) / 2199023255552)⟩, ⟨((213521452165 : Rat) / 137438953472), ((854085808661 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G028082F00AtU_exact : edge q11EdgeS000G028082F00U q11EdgeS000G028082Y = q11EdgeS000G028082F00 := by
  refine q11Edge082_exact q11EdgeS000G028082F00U q11EdgeS000G028082Y q11EdgeS000G028082F00LogArgument q11EdgeS000G028082F00AtanArgument q11EdgeS000G028082F00LogValue q11EdgeS000G028082F00AtanValue q11EdgeS000G028082F00
    q11EdgeS000G028082F00LogArgument_exact q11EdgeS000G028082F00AtanArgument_exact q11EdgeS000G028082F00LogValue_exact q11EdgeS000G028082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F00U = N3.frac (14532835983600387873069) (5002389890224093405000) := rfl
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
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (14532835983600387873069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532835983600387873069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082F00LogValue.lo = N3.frac (2345573183963) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082F00LogValue.hi = N3.frac (2345573183965) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345573183963 : Int) * (2199023255552 : Int) = (2345573183963 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.lo) = N3.frac (2345573183963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345573183965 : Int) * (2199023255552 : Int) = (2345573183965 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.hi) = N3.frac (2345573183965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082F00AtanValue.lo = N3.frac (213521452165) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G028082F00AtanValue.hi = N3.frac (854085808661) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345573183963 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146549928411 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.lo) - (1 : Rat)) = N3.frac (146549928411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532835983600387873069 : Int) * (146549928411 : Int) * (11000371701940997778290832834560000 : Int) = (2129786073005441612830094504863359 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.lo) - (1 : Rat))) = N3.frac (2129786073005441612830094504863359) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074255049017675564286214144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (213521452165 : Int) * (1074255049017675564286214144 : Int) = (83516253018159893091015625 : Int) * 1000477978044818681 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082F00AtanValue.lo) = N3.frac (83516253018159893091015625) (1074255049017675564286214144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074255049017675564286214144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2129786073005441612830094504863359 : Int) * 1074255049017675564286214144 + (83516253018159893091015625 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (2984992503911398918082094504863359 : Int) * 11000371701940997778290832834560000 * 1074255049017675564286214144 := rfl
  have hBridge57 : ((q11EdgeS000G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F00AtanValue.lo)) = N3.frac (2984992503911398918082094504863359) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345573183965 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146549928413 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.hi) - (1 : Rat)) = N3.frac (146549928413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532835983600387873069 : Int) * (146549928413 : Int) * (11000371701940997778290832834560000 : Int) = (2129786073034507284797295280609497 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.hi) - (1 : Rat))) = N3.frac (2129786073034507284797295280609497) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (854085808661 : Int) * (4297020196070702257144856576 : Int) = (334065012073030709892265625 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082F00AtanValue.hi) = N3.frac (334065012073030709892265625) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2129786073034507284797295280609497 : Int) * 4297020196070702257144856576 + (334065012073030709892265625 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (2984992503941465902121495280609497 : Int) * 11000371701940997778290832834560000 * 4297020196070702257144856576 := rfl
  have hBridge77 : ((q11EdgeS000G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F00AtanValue.hi)) = N3.frac (2984992503941465902121495280609497) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (298356642466 : Int) * 11000371701940997778290832834560000 ≤ (2984992503911398918082094504863359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5666078936910660455585354124099584 rfl
  have hInt80 : (2984992503911398918082094504863359 : Int) * 1099511627776 < ((298356642466 : Int)+1) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5334292765030337322705478710460415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F00AtanValue.lo))) = N3.frac (298356642466) 1099511627776 := root129_rdn_cert (298356642466 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((298356642470 : Int)-1) * 11000371701940997778290832834560000 < (2984992503941465902121495280609497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5723962394564225780986188945948671 rfl
  have hInt84 : (2984992503941465902121495280609497 : Int) * 1099511627776 ≤ (298356642470 : Int) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5276409307376771997304643888611328 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F00AtanValue.hi))) = N3.frac (298356642470) 1099511627776 := root129_rup_cert (298356642470 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082F00.g.lo = N3.frac (149178321233) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (298356642466 : Int) * 549755813888 = (149178321233 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F00AtanValue.lo))) = q11EdgeS000G028082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082F00.g.hi = N3.frac (149178321235) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (298356642470 : Int) * 549755813888 = (149178321235 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F00AtanValue.hi))) = q11EdgeS000G028082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082F00.l.lo = N3.frac (2345573183963) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345573183963 : Int) * 2199023255552 = (2345573183963 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.lo) = q11EdgeS000G028082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082F00.l.hi = N3.frac (2345573183965) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345573183965 : Int) * 2199023255552 = (2345573183965 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F00LogValue.hi) = q11EdgeS000G028082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082F00.a.lo = N3.frac (213521452165) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213521452165 : Int) * 137438953472 = (213521452165 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G028082F00AtanValue.lo = q11EdgeS000G028082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082F00.a.hi = N3.frac (854085808661) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (854085808661 : Int) * 549755813888 = (854085808661 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G028082F00AtanValue.hi = q11EdgeS000G028082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082F00_exact : edge (q11EdgeS000G028082X + frequencyEdge 0) q11EdgeS000G028082Y = q11EdgeS000G028082F00 := by
  rw [q11EdgeS000G028082F00U_exact]
  exact q11EdgeS000G028082F00AtU_exact

end Li2Lean.P0.Q11Data
end
