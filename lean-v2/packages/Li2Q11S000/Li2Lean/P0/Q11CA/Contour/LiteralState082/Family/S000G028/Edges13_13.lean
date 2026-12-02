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
def q11EdgeS000G028082F04U : Rat := ((34542395544496761493069 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082F04LogArgument : Rat := ((1193239754069090561031284096950068142135038761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082F04AtanArgument : Rat := ((34542395544496761493069 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082F04U_exact : q11EdgeS000G028082X + frequencyEdge 4 = q11EdgeS000G028082F04U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 2 + (9 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (34542395544496761493069 : Int) * 5002389890224093405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G028082X + frequencyEdge 4) = N3.frac (34542395544496761493069) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082F04U = N3.frac (34542395544496761493069) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34542395544496761493069 : Int) * 5002389890224093405000 = (34542395544496761493069 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X + frequencyEdge 4) = q11EdgeS000G028082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082F04LogArgument_exact : q11EdgeS000G028082F04U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082F04LogArgument := by
  have hBridge1 : q11EdgeS000G028082F04U = N3.frac (34542395544496761493069) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34542395544496761493069 : Int) * (34542395544496761493069 : Int) * (25023904613816217267225568754164494025000000 : Int) = (1193177089952469719905481596950068142135038761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082F04U * q11EdgeS000G028082F04U) = N3.frac (1193177089952469719905481596950068142135038761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04U ^ 2) = (q11EdgeS000G028082F04U * q11EdgeS000G028082F04U) := pow_two q11EdgeS000G028082F04U
  have hBridge8 : (q11EdgeS000G028082F04U ^ 2) = N3.frac (1193177089952469719905481596950068142135038761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1193177089952469719905481596950068142135038761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (1193239754069090561031284096950068142135038761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082F04U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (1193239754069090561031284096950068142135038761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082F04LogArgument = N3.frac (1193239754069090561031284096950068142135038761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1193239754069090561031284096950068142135038761 : Int) * 25023904613816217267225568754164494025000000 = (1193239754069090561031284096950068142135038761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082F04U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082F04AtanArgument_exact : q11EdgeS000G028082F04U / q11EdgeS000G028082Y = q11EdgeS000G028082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G028082F04U = N3.frac (34542395544496761493069) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34542395544496761493069 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (34542395544496761493069 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082F04U / q11EdgeS000G028082Y) = N3.frac (34542395544496761493069) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082F04AtanArgument = N3.frac (34542395544496761493069) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34542395544496761493069 : Int) * 250328018050000000000 = (34542395544496761493069 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082F04U / q11EdgeS000G028082Y) = q11EdgeS000G028082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082F04LogK : Int := 6
def q11EdgeS000G028082F04LogDown : Rat := ((409602402111 : Rat) / 549755813888)
def q11EdgeS000G028082F04LogUp : Rat := ((819204804223 : Rat) / 1099511627776)
def q11EdgeS000G028082F04LogY : Rat := ((-140153411777 : Rat) / 959358215999)
theorem q11EdgeS000G028082F04LogK_exact : logRed q11EdgeS000G028082F04LogArgument = q11EdgeS000G028082F04LogK := by
  have hBridge1 : q11EdgeS000G028082F04LogArgument = N3.frac (1193239754069090561031284096950068142135038761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1580589182064690652142083336827860917159 : Int) * 1193239754069090561031284096950068142135038761 + (75368807386271152151712947924777632229019 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082F04LogArgument.num = (1193239754069090561031284096950068142135038761 : Int) ∧ q11EdgeS000G028082F04LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (-1580589182064690652142083336827860917159) (75368807386271152151712947924777632229019) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1193239754069090561031284096950068142135038761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1193239754069090561031284096950068142135038761 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1193239754069090561031284096950068142135038761 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1193239754069090561031284096950068142135038761 : Int) * 1 * (800764947642118952551218200133263808800000000 : Int) = (1193239754069090561031284096950068142135038761 : Int) * 25023904613816217267225568754164494025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082F04LogArgument / pow2z (5 : Int)) = N3.frac (1193239754069090561031284096950068142135038761) (800764947642118952551218200133263808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800764947642118952551218200133263808800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800764947642118952551218200133263808799999999 rfl
  have hInt41 : (4 : Int) * 800764947642118952551218200133263808800000000 < (1193239754069090561031284096950068142135038761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376659471638795872888979490317149191205116282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G028082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G028082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1193239754069090561031284096950068142135038761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G028082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G028082F04LogDown_exact : rdn (q11EdgeS000G028082F04LogArgument / pow2z q11EdgeS000G028082F04LogK) = q11EdgeS000G028082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F04LogArgument = N3.frac (1193239754069090561031284096950068142135038761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601529895284237905102436400266527617600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193239754069090561031284096950068142135038761 : Int) * 1 * (1601529895284237905102436400266527617600000000 : Int) = (1193239754069090561031284096950068142135038761 : Int) * 25023904613816217267225568754164494025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F04LogArgument / pow2z q11EdgeS000G028082F04LogK) = N3.frac (1193239754069090561031284096950068142135038761) (1601529895284237905102436400266527617600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601529895284237905102436400266527617600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819204804222 : Int) * 1601529895284237905102436400266527617600000000 ≤ (1193239754069090561031284096950068142135038761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1535408235551424561524434357252518604764225536 rfl
  have hInt18 : (1193239754069090561031284096950068142135038761 : Int) * 1099511627776 < ((819204804222 : Int)+1) * 1601529895284237905102436400266527617600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66121659732813343578002043014009012835774463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082F04LogArgument / pow2z q11EdgeS000G028082F04LogK)) = N3.frac (819204804222) 1099511627776 := root129_rdn_cert (819204804222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F04LogDown = N3.frac (409602402111) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819204804222 : Int) * 549755813888 = (409602402111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082F04LogArgument / pow2z q11EdgeS000G028082F04LogK)) = q11EdgeS000G028082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F04LogUp_exact : rup (q11EdgeS000G028082F04LogArgument / pow2z q11EdgeS000G028082F04LogK) = q11EdgeS000G028082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F04LogArgument = N3.frac (1193239754069090561031284096950068142135038761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601529895284237905102436400266527617600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193239754069090561031284096950068142135038761 : Int) * 1 * (1601529895284237905102436400266527617600000000 : Int) = (1193239754069090561031284096950068142135038761 : Int) * 25023904613816217267225568754164494025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F04LogArgument / pow2z q11EdgeS000G028082F04LogK) = N3.frac (1193239754069090561031284096950068142135038761) (1601529895284237905102436400266527617600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601529895284237905102436400266527617600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819204804223 : Int)-1) * 1601529895284237905102436400266527617600000000 < (1193239754069090561031284096950068142135038761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1535408235551424561524434357252518604764225535 rfl
  have hInt18 : (1193239754069090561031284096950068142135038761 : Int) * 1099511627776 ≤ (819204804223 : Int) * 1601529895284237905102436400266527617600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66121659732813343578002043014009012835774464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082F04LogArgument / pow2z q11EdgeS000G028082F04LogK)) = N3.frac (819204804223) 1099511627776 := root129_rup_cert (819204804223 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F04LogUp = N3.frac (819204804223) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819204804223 : Int) * 1099511627776 = (819204804223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082F04LogArgument / pow2z q11EdgeS000G028082F04LogK)) = q11EdgeS000G028082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F04LogY_exact : logCoordinate q11EdgeS000G028082F04LogDown = q11EdgeS000G028082F04LogY := by
  have hBridge1 : q11EdgeS000G028082F04LogDown = N3.frac (409602402111) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409602402111 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140153411777 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082F04LogDown - (1 : Rat)) = N3.frac (-140153411777) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409602402111 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959358215999 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082F04LogDown + (1 : Rat)) = N3.frac (959358215999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140153411777 : Int) * 549755813888 * (959358215999 : Int) = (-140153411777 : Int) * 549755813888 * (959358215999 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082F04LogDown - (1 : Rat)) / (q11EdgeS000G028082F04LogDown + (1 : Rat))) = N3.frac (-140153411777) (959358215999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082F04LogDown = ((q11EdgeS000G028082F04LogDown - (1 : Rat)) / (q11EdgeS000G028082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082F04LogDown = N3.frac (-140153411777) (959358215999) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt23 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140153411777 : Int) * 959358215999 = (-140153411777 : Int) * 959358215999 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082F04LogDown = q11EdgeS000G028082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082F04LogH0 : Rat := ((2304781884461478766694518514995821739367797290632714733231830804529311539439605723119454016965670823929787512618620806480748 : Rat) / 2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465)
def q11EdgeS000G028082F04LogH1 : Rat := ((839536436539433090644510616891052110978697967977326985220103360257481861550366260947264327970643427 : Rat) / 2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465)
def q11EdgeS000G028082F04LogH2 : Rat := ((548654405665887757159120522837283691338032652222735301388521298267294742368 : Rat) / 2701394643114702830003478586045844298162766887336342187101253492688289363465)
def q11EdgeS000G028082F04LogH3 : Rat := ((85277056135601840012003565697529008942201459052015 : Rat) / 587024776047525625053112883963092095516990673248693)
def q11EdgeS000G028082F04LogH4 : Rat := ((10300836862147223235927572 : Rat) / 91116450473873610017232099)
def q11EdgeS000G028082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F04LogP1 : Rat := ((19642978832733322297729 : Rat) / 920368186604783939568001)
def q11EdgeS000G028082F04LogP2 : Rat := ((385846617423209352967186458937402540118557441 : Rat) / 847077598914178391130033021591763485594503136001)
def q11EdgeS000G028082F04LogP3 : Rat := ((7579176938725853633898610291435735866620205722437830558706990351489 : Rat) / 779623273626176862915866835799666464116238639923908279105700863690704001)
def q11EdgeS000G028082F04LogP4 : Rat := ((148877612176932483429401770817316983779499456545383439434440929081391648672656146816468481 : Rat) / 717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001)
def q11EdgeS000G028082F04LogP5 : Rat := ((2924399784659365483338924829027219975746451529324589112293444594073598490351053250192158279835182426944226379649 : Rat) / 660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001)
def q11EdgeS000G028082F04LogP6 : Rat := ((57443923068513802089342547800042194157881750218136446677280436845038372986663100183508985028462167881870213364801925358822539764517121 : Rat) / 607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001)
theorem q11EdgeS000G028082F04LogH6_exact : hsum (q11EdgeS000G028082F04LogY ^ 2) 6 0 = q11EdgeS000G028082F04LogH6 := by
  have hBridge1 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt2 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge6 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge8 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082F04LogH5_exact : hsum (q11EdgeS000G028082F04LogY ^ 2) 5 1 = q11EdgeS000G028082F04LogH5 := by
  have hBridge1 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt2 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge6 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge8 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19642978832733322297729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920368186604783939568001 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH6)) = q11EdgeS000G028082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 5 0 q11EdgeS000G028082F04LogH6 q11EdgeS000G028082F04LogH5 q11EdgeS000G028082F04LogH6_exact hBridge32
theorem q11EdgeS000G028082F04LogH4_exact : hsum (q11EdgeS000G028082F04LogY ^ 2) 4 2 = q11EdgeS000G028082F04LogH4 := by
  have hBridge1 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt2 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge6 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge8 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F04LogH4 = N3.frac (10300836862147223235927572) (91116450473873610017232099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10124050052652623335248011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19642978832733322297729 : Int) * (1 : Int) * (10124050052652623335248011 : Int) = (19642978832733322297729 : Int) * 920368186604783939568001 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH5) = N3.frac (19642978832733322297729) (10124050052652623335248011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10124050052652623335248011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91116450473873610017232099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10124050052652623335248011 + (19642978832733322297729 : Int) * 9) * (91116450473873610017232099 : Int) = (10300836862147223235927572 : Int) * 9 * 10124050052652623335248011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH5)) = N3.frac (10300836862147223235927572) (91116450473873610017232099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91116450473873610017232099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91116450473873610017232099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10300836862147223235927572 : Int) * 91116450473873610017232099 = (10300836862147223235927572 : Int) * 91116450473873610017232099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH5)) = q11EdgeS000G028082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 4 1 q11EdgeS000G028082F04LogH5 q11EdgeS000G028082F04LogH4 q11EdgeS000G028082F04LogH5_exact hBridge32
theorem q11EdgeS000G028082F04LogH3_exact : hsum (q11EdgeS000G028082F04LogY ^ 2) 3 3 = q11EdgeS000G028082F04LogH3 := by
  have hBridge1 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt2 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge6 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge8 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F04LogH3 = N3.frac (85277056135601840012003565697529008942201459052015) (587024776047525625053112883963092095516990673248693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F04LogH4 = N3.frac (10300836862147223235927572) (91116450473873610017232099) := rfl
  have hInt19 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91116450473873610017232099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83860682292503660721873269137584585073855810464099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19642978832733322297729 : Int) * (10300836862147223235927572 : Int) * (83860682292503660721873269137584585073855810464099 : Int) = (202339120442597041447185222849203409763664083988 : Int) * 920368186604783939568001 * 91116450473873610017232099 := rfl
  have hBridge23 : ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH4) = N3.frac (202339120442597041447185222849203409763664083988) (83860682292503660721873269137584585073855810464099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83860682292503660721873269137584585073855810464099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587024776047525625053112883963092095516990673248693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83860682292503660721873269137584585073855810464099 + (202339120442597041447185222849203409763664083988 : Int) * 7) * (587024776047525625053112883963092095516990673248693 : Int) = (85277056135601840012003565697529008942201459052015 : Int) * 7 * 83860682292503660721873269137584585073855810464099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH4)) = N3.frac (85277056135601840012003565697529008942201459052015) (587024776047525625053112883963092095516990673248693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587024776047525625053112883963092095516990673248693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587024776047525625053112883963092095516990673248693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85277056135601840012003565697529008942201459052015 : Int) * 587024776047525625053112883963092095516990673248693 = (85277056135601840012003565697529008942201459052015 : Int) * 587024776047525625053112883963092095516990673248693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH4)) = q11EdgeS000G028082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 3 2 q11EdgeS000G028082F04LogH4 q11EdgeS000G028082F04LogH3 q11EdgeS000G028082F04LogH4_exact hBridge32
theorem q11EdgeS000G028082F04LogH2_exact : hsum (q11EdgeS000G028082F04LogY ^ 2) 2 4 = q11EdgeS000G028082F04LogH2 := by
  have hBridge1 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt2 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge6 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge8 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F04LogH2 = N3.frac (548654405665887757159120522837283691338032652222735301388521298267294742368) (2701394643114702830003478586045844298162766887336342187101253492688289363465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F04LogH3 = N3.frac (85277056135601840012003565697529008942201459052015) (587024776047525625053112883963092095516990673248693) := rfl
  have hInt19 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587024776047525625053112883963092095516990673248693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (540278928622940566000695717209168859632553377467268437420250698537657872693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19642978832733322297729 : Int) * (85277056135601840012003565697529008942201459052015 : Int) * (540278928622940566000695717209168859632553377467268437420250698537657872693 : Int) = (1675095408589438231684961125622966341095854951093372793654119945927373935 : Int) * 920368186604783939568001 * 587024776047525625053112883963092095516990673248693 := rfl
  have hBridge23 : ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH3) = N3.frac (1675095408589438231684961125622966341095854951093372793654119945927373935) (540278928622940566000695717209168859632553377467268437420250698537657872693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540278928622940566000695717209168859632553377467268437420250698537657872693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2701394643114702830003478586045844298162766887336342187101253492688289363465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 540278928622940566000695717209168859632553377467268437420250698537657872693 + (1675095408589438231684961125622966341095854951093372793654119945927373935 : Int) * 5) * (2701394643114702830003478586045844298162766887336342187101253492688289363465 : Int) = (548654405665887757159120522837283691338032652222735301388521298267294742368 : Int) * 5 * 540278928622940566000695717209168859632553377467268437420250698537657872693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH3)) = N3.frac (548654405665887757159120522837283691338032652222735301388521298267294742368) (2701394643114702830003478586045844298162766887336342187101253492688289363465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2701394643114702830003478586045844298162766887336342187101253492688289363465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2701394643114702830003478586045844298162766887336342187101253492688289363465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548654405665887757159120522837283691338032652222735301388521298267294742368 : Int) * 2701394643114702830003478586045844298162766887336342187101253492688289363465 = (548654405665887757159120522837283691338032652222735301388521298267294742368 : Int) * 2701394643114702830003478586045844298162766887336342187101253492688289363465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH3)) = q11EdgeS000G028082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 2 3 q11EdgeS000G028082F04LogH3 q11EdgeS000G028082F04LogH2 q11EdgeS000G028082F04LogH3_exact hBridge32
theorem q11EdgeS000G028082F04LogH1_exact : hsum (q11EdgeS000G028082F04LogY ^ 2) 1 5 = q11EdgeS000G028082F04LogH1 := by
  have hBridge1 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt2 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge6 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge8 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F04LogH1 = N3.frac (839536436539433090644510616891052110978697967977326985220103360257481861550366260947264327970643427) (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F04LogH2 = N3.frac (548654405665887757159120522837283691338032652222735301388521298267294742368) (2701394643114702830003478586045844298162766887336342187101253492688289363465) := rfl
  have hInt19 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2701394643114702830003478586045844298162766887336342187101253492688289363465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19642978832733322297729 : Int) * (548654405665887757159120522837283691338032652222735301388521298267294742368 : Int) * (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 : Int) = (10777206876980914587786608572184072760607673839057032193288268279953220664830544281062182846482272 : Int) * 920368186604783939568001 * 2701394643114702830003478586045844298162766887336342187101253492688289363465 := rfl
  have hBridge23 : ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH2) = N3.frac (10777206876980914587786608572184072760607673839057032193288268279953220664830544281062182846482272) (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 + (10777206876980914587786608572184072760607673839057032193288268279953220664830544281062182846482272 : Int) * 3) * (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 : Int) = (839536436539433090644510616891052110978697967977326985220103360257481861550366260947264327970643427 : Int) * 3 * 2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH2)) = N3.frac (839536436539433090644510616891052110978697967977326985220103360257481861550366260947264327970643427) (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (839536436539433090644510616891052110978697967977326985220103360257481861550366260947264327970643427 : Int) * 2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 = (839536436539433090644510616891052110978697967977326985220103360257481861550366260947264327970643427 : Int) * 2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH2)) = q11EdgeS000G028082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 1 4 q11EdgeS000G028082F04LogH2 q11EdgeS000G028082F04LogH1 q11EdgeS000G028082F04LogH2_exact hBridge32
theorem q11EdgeS000G028082F04LogH0_exact : hsum (q11EdgeS000G028082F04LogY ^ 2) 0 6 = q11EdgeS000G028082F04LogH0 := by
  have hBridge1 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt2 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge6 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge8 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F04LogH0 = N3.frac (2304781884461478766694518514995821739367797290632714733231830804529311539439605723119454016965670823929787512618620806480748) (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F04LogH1 = N3.frac (839536436539433090644510616891052110978697967977326985220103360257481861550366260947264327970643427) (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465) := rfl
  have hInt19 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19642978832733322297729 : Int) * (839536436539433090644510616891052110978697967977326985220103360257481861550366260947264327970643427 : Int) * (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 : Int) = (16490996452252446321480773151936686725262760560383222527470703853766948895004689625409756307375420631065086545546190877283 : Int) * 920368186604783939568001 * 2486277688987356528170172024956604114654270882414809859080445275932585922656607149998606435372483465 := rfl
  have hBridge23 : ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH1) = N3.frac (16490996452252446321480773151936686725262760560383222527470703853766948895004689625409756307375420631065086545546190877283) (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 + (16490996452252446321480773151936686725262760560383222527470703853766948895004689625409756307375420631065086545546190877283 : Int) * 1) * (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 : Int) = (2304781884461478766694518514995821739367797290632714733231830804529311539439605723119454016965670823929787512618620806480748 : Int) * 1 * 2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH1)) = N3.frac (2304781884461478766694518514995821739367797290632714733231830804529311539439605723119454016965670823929787512618620806480748) (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2304781884461478766694518514995821739367797290632714733231830804529311539439605723119454016965670823929787512618620806480748 : Int) * 2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 = (2304781884461478766694518514995821739367797290632714733231830804529311539439605723119454016965670823929787512618620806480748 : Int) * 2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F04LogY ^ 2) * q11EdgeS000G028082F04LogH1)) = q11EdgeS000G028082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 0 5 q11EdgeS000G028082F04LogH1 q11EdgeS000G028082F04LogH0 q11EdgeS000G028082F04LogH1_exact hBridge32
theorem q11EdgeS000G028082F04LogP0_exact : (q11EdgeS000G028082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F04LogP0 := by
  have hBridge1 : q11EdgeS000G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082F04LogP1_exact : (q11EdgeS000G028082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F04LogP1 := by
  have hBridge1 : q11EdgeS000G028082F04LogP1 = N3.frac (19642978832733322297729) (920368186604783939568001) := rfl
  have hBridge2 : q11EdgeS000G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt4 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge8 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge10 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19642978832733322297729 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 1 * 920368186604783939568001 := rfl
  have hBridge15 : (q11EdgeS000G028082F04LogP0 * (q11EdgeS000G028082F04LogY ^ 2)) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19642978832733322297729 : Int) * 920368186604783939568001 = (19642978832733322297729 : Int) * 920368186604783939568001 := rfl
  have hBridge19 : (q11EdgeS000G028082F04LogP0 * (q11EdgeS000G028082F04LogY ^ 2)) = q11EdgeS000G028082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 0 q11EdgeS000G028082F04LogP0 q11EdgeS000G028082F04LogP1 q11EdgeS000G028082F04LogP0_exact hBridge19
theorem q11EdgeS000G028082F04LogP2_exact : (q11EdgeS000G028082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F04LogP2 := by
  have hBridge1 : q11EdgeS000G028082F04LogP2 = N3.frac (385846617423209352967186458937402540118557441) (847077598914178391130033021591763485594503136001) := rfl
  have hBridge2 : q11EdgeS000G028082F04LogP1 = N3.frac (19642978832733322297729) (920368186604783939568001) := rfl
  have hBridge3 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt4 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge8 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge10 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge9.trans hBridge8
  have hInt11 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847077598914178391130033021591763485594503136001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19642978832733322297729 : Int) * (19642978832733322297729 : Int) * (847077598914178391130033021591763485594503136001 : Int) = (385846617423209352967186458937402540118557441 : Int) * 920368186604783939568001 * 920368186604783939568001 := rfl
  have hBridge15 : (q11EdgeS000G028082F04LogP1 * (q11EdgeS000G028082F04LogY ^ 2)) = N3.frac (385846617423209352967186458937402540118557441) (847077598914178391130033021591763485594503136001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847077598914178391130033021591763485594503136001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847077598914178391130033021591763485594503136001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (385846617423209352967186458937402540118557441 : Int) * 847077598914178391130033021591763485594503136001 = (385846617423209352967186458937402540118557441 : Int) * 847077598914178391130033021591763485594503136001 := rfl
  have hBridge19 : (q11EdgeS000G028082F04LogP1 * (q11EdgeS000G028082F04LogY ^ 2)) = q11EdgeS000G028082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 1 q11EdgeS000G028082F04LogP1 q11EdgeS000G028082F04LogP2 q11EdgeS000G028082F04LogP1_exact hBridge19
theorem q11EdgeS000G028082F04LogP3_exact : (q11EdgeS000G028082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F04LogP3 := by
  have hBridge1 : q11EdgeS000G028082F04LogP3 = N3.frac (7579176938725853633898610291435735866620205722437830558706990351489) (779623273626176862915866835799666464116238639923908279105700863690704001) := rfl
  have hBridge2 : q11EdgeS000G028082F04LogP2 = N3.frac (385846617423209352967186458937402540118557441) (847077598914178391130033021591763485594503136001) := rfl
  have hBridge3 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt4 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge8 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge10 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge9.trans hBridge8
  have hInt11 : (847077598914178391130033021591763485594503136001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779623273626176862915866835799666464116238639923908279105700863690704001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385846617423209352967186458937402540118557441 : Int) * (19642978832733322297729 : Int) * (779623273626176862915866835799666464116238639923908279105700863690704001 : Int) = (7579176938725853633898610291435735866620205722437830558706990351489 : Int) * 847077598914178391130033021591763485594503136001 * 920368186604783939568001 := rfl
  have hBridge15 : (q11EdgeS000G028082F04LogP2 * (q11EdgeS000G028082F04LogY ^ 2)) = N3.frac (7579176938725853633898610291435735866620205722437830558706990351489) (779623273626176862915866835799666464116238639923908279105700863690704001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779623273626176862915866835799666464116238639923908279105700863690704001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779623273626176862915866835799666464116238639923908279105700863690704001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7579176938725853633898610291435735866620205722437830558706990351489 : Int) * 779623273626176862915866835799666464116238639923908279105700863690704001 = (7579176938725853633898610291435735866620205722437830558706990351489 : Int) * 779623273626176862915866835799666464116238639923908279105700863690704001 := rfl
  have hBridge19 : (q11EdgeS000G028082F04LogP2 * (q11EdgeS000G028082F04LogY ^ 2)) = q11EdgeS000G028082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 2 q11EdgeS000G028082F04LogP2 q11EdgeS000G028082F04LogP3 q11EdgeS000G028082F04LogP2_exact hBridge19
theorem q11EdgeS000G028082F04LogP4_exact : (q11EdgeS000G028082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F04LogP4 := by
  have hBridge1 : q11EdgeS000G028082F04LogP4 = N3.frac (148877612176932483429401770817316983779499456545383439434440929081391648672656146816468481) (717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001) := rfl
  have hBridge2 : q11EdgeS000G028082F04LogP3 = N3.frac (7579176938725853633898610291435735866620205722437830558706990351489) (779623273626176862915866835799666464116238639923908279105700863690704001) := rfl
  have hBridge3 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt4 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge8 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge10 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge9.trans hBridge8
  have hInt11 : (779623273626176862915866835799666464116238639923908279105700863690704001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7579176938725853633898610291435735866620205722437830558706990351489 : Int) * (19642978832733322297729 : Int) * (717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001 : Int) = (148877612176932483429401770817316983779499456545383439434440929081391648672656146816468481 : Int) * 779623273626176862915866835799666464116238639923908279105700863690704001 * 920368186604783939568001 := rfl
  have hBridge15 : (q11EdgeS000G028082F04LogP3 * (q11EdgeS000G028082F04LogY ^ 2)) = N3.frac (148877612176932483429401770817316983779499456545383439434440929081391648672656146816468481) (717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148877612176932483429401770817316983779499456545383439434440929081391648672656146816468481 : Int) * 717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001 = (148877612176932483429401770817316983779499456545383439434440929081391648672656146816468481 : Int) * 717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001 := rfl
  have hBridge19 : (q11EdgeS000G028082F04LogP3 * (q11EdgeS000G028082F04LogY ^ 2)) = q11EdgeS000G028082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 3 q11EdgeS000G028082F04LogP3 q11EdgeS000G028082F04LogP4 q11EdgeS000G028082F04LogP3_exact hBridge19
theorem q11EdgeS000G028082F04LogP5_exact : (q11EdgeS000G028082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F04LogP5 := by
  have hBridge1 : q11EdgeS000G028082F04LogP5 = N3.frac (2924399784659365483338924829027219975746451529324589112293444594073598490351053250192158279835182426944226379649) (660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001) := rfl
  have hBridge2 : q11EdgeS000G028082F04LogP4 = N3.frac (148877612176932483429401770817316983779499456545383439434440929081391648672656146816468481) (717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001) := rfl
  have hBridge3 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt4 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge8 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge10 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge9.trans hBridge8
  have hInt11 : (717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148877612176932483429401770817316983779499456545383439434440929081391648672656146816468481 : Int) * (19642978832733322297729 : Int) * (660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001 : Int) = (2924399784659365483338924829027219975746451529324589112293444594073598490351053250192158279835182426944226379649 : Int) * 717540458582209676239587885990361937851160427825341950672567179201323498602195425685023502272001 * 920368186604783939568001 := rfl
  have hBridge15 : (q11EdgeS000G028082F04LogP4 * (q11EdgeS000G028082F04LogY ^ 2)) = N3.frac (2924399784659365483338924829027219975746451529324589112293444594073598490351053250192158279835182426944226379649) (660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2924399784659365483338924829027219975746451529324589112293444594073598490351053250192158279835182426944226379649 : Int) * 660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001 = (2924399784659365483338924829027219975746451529324589112293444594073598490351053250192158279835182426944226379649 : Int) * 660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001 := rfl
  have hBridge19 : (q11EdgeS000G028082F04LogP4 * (q11EdgeS000G028082F04LogY ^ 2)) = q11EdgeS000G028082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 4 q11EdgeS000G028082F04LogP4 q11EdgeS000G028082F04LogP5 q11EdgeS000G028082F04LogP4_exact hBridge19
theorem q11EdgeS000G028082F04LogP6_exact : (q11EdgeS000G028082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F04LogP6 := by
  have hBridge1 : q11EdgeS000G028082F04LogP6 = N3.frac (57443923068513802089342547800042194157881750218136446677280436845038372986663100183508985028462167881870213364801925358822539764517121) (607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001) := rfl
  have hBridge2 : q11EdgeS000G028082F04LogP5 = N3.frac (2924399784659365483338924829027219975746451529324589112293444594073598490351053250192158279835182426944226379649) (660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001) := rfl
  have hBridge3 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hInt4 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge8 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge10 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge9.trans hBridge8
  have hInt11 : (660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2924399784659365483338924829027219975746451529324589112293444594073598490351053250192158279835182426944226379649 : Int) * (19642978832733322297729 : Int) * (607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001 : Int) = (57443923068513802089342547800042194157881750218136446677280436845038372986663100183508985028462167881870213364801925358822539764517121 : Int) * 660401410680873396933055625351770577963213428592303466292744617799579968411140269406650580276564329956341248505937840001 * 920368186604783939568001 := rfl
  have hBridge15 : (q11EdgeS000G028082F04LogP5 * (q11EdgeS000G028082F04LogY ^ 2)) = N3.frac (57443923068513802089342547800042194157881750218136446677280436845038372986663100183508985028462167881870213364801925358822539764517121) (607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57443923068513802089342547800042194157881750218136446677280436845038372986663100183508985028462167881870213364801925358822539764517121 : Int) * 607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001 = (57443923068513802089342547800042194157881750218136446677280436845038372986663100183508985028462167881870213364801925358822539764517121 : Int) * 607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001 := rfl
  have hBridge19 : (q11EdgeS000G028082F04LogP5 * (q11EdgeS000G028082F04LogY ^ 2)) = q11EdgeS000G028082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04LogY ^ 2) 5 q11EdgeS000G028082F04LogP5 q11EdgeS000G028082F04LogP6 q11EdgeS000G028082F04LogP5_exact hBridge19
def q11EdgeS000G028082F04LogPositive : QI := ⟨((4249168037093 : Rat) / 1099511627776), ((4249168037157 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082F04LogPositive_exact : logPos q11EdgeS000G028082F04LogArgument q11EdgeS000G028082F04LogK = q11EdgeS000G028082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082F04LogArgument q11EdgeS000G028082F04LogK q11EdgeS000G028082F04LogDown q11EdgeS000G028082F04LogUp q11EdgeS000G028082F04LogY q11EdgeS000G028082F04LogH0 q11EdgeS000G028082F04LogP6 q11EdgeS000G028082F04LogPositive
    q11EdgeS000G028082F04LogDown_exact q11EdgeS000G028082F04LogUp_exact q11EdgeS000G028082F04LogY_exact q11EdgeS000G028082F04LogH0_exact q11EdgeS000G028082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F04LogDown = N3.frac (409602402111) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G028082F04LogUp = N3.frac (819204804223) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082F04LogY = N3.frac (-140153411777) (959358215999) := rfl
  have hBridge7 : q11EdgeS000G028082F04LogH0 = N3.frac (2304781884461478766694518514995821739367797290632714733231830804529311539439605723119454016965670823929787512618620806480748) (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465) := rfl
  have hBridge8 : q11EdgeS000G028082F04LogP6 = N3.frac (57443923068513802089342547800042194157881750218136446677280436845038372986663100183508985028462167881870213364801925358822539764517121) (607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409602402111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409602402110 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959358215999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959358215998 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140153411777 : Int) * 1 < (0 : Int) * 959358215999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140153411776 rfl
  have hBridge16 : q11EdgeS000G028082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082F04LogY) = N3.frac (140153411777) (959358215999) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140153411777) (959358215999))
  have hInt18 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140153411777 : Int) * (2304781884461478766694518514995821739367797290632714733231830804529311539439605723119454016965670823929787512618620806480748 : Int) * (2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 : Int) = (-323023044509099671482878966600959953672103265327511812874015488750789796853396836734886687799206407059266374592150145448516104666969196 : Int) * 959358215999 * 2288290888009226320373037741843885052642534530072331510704360100675544590544601033494044260658295403298722426073074615603465 := rfl
  have hBridge22 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0) = N3.frac (-323023044509099671482878966600959953672103265327511812874015488750789796853396836734886687799206407059266374592150145448516104666969196) (2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-323023044509099671482878966600959953672103265327511812874015488750789796853396836734886687799206407059266374592150145448516104666969196 : Int) * (2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 : Int) = (-646046089018199342965757933201919907344206530655023625748030977501579593706793673469773375598412814118532749184300290897032209333938392 : Int) * 1 * 2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) = N3.frac (-646046089018199342965757933201919907344206530655023625748030977501579593706793673469773375598412814118532749184300290897032209333938392) (2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583109866523177397376791268026212139294937922503652321242837104808997890085068696254762252533487750382707701733260891890379827507368862833856254720488807999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140153411777 : Int) * (57443923068513802089342547800042194157881750218136446677280436845038372986663100183508985028462167881870213364801925358822539764517121 : Int) * (583109866523177397376791268026212139294937922503652321242837104808997890085068696254762252533487750382707701733260891890379827507368862833856254720488807999 : Int) = (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017 : Int) * 959358215999 * 607812448779596640078778315967735369465898917024668729328797214927199505320123193441314496155760305573766475189945794309609345443577742997408001 := rfl
  have hBridge32 : ((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) = N3.frac (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017) (583109866523177397376791268026212139294937922503652321242837104808997890085068696254762252533487750382707701733260891890379827507368862833856254720488807999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959358215999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140153411777 : Int) * (-140153411777 : Int) * (920368186604783939568001 : Int) = (19642978832733322297729 : Int) * 959358215999 * 959358215999 := rfl
  have hBridge37 : (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) = N3.frac (19642978832733322297729) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082F04LogY ^ 2) = (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogY) := pow_two q11EdgeS000G028082F04LogY
  have hBridge39 : (q11EdgeS000G028082F04LogY ^ 2) = N3.frac (19642978832733322297729) (920368186604783939568001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920368186604783939568001 - (19642978832733322297729 : Int) * 1) * (920368186604783939568001 : Int) = (900725207772050617270272 : Int) * 1 * 920368186604783939568001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2)) = N3.frac (900725207772050617270272) (920368186604783939568001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (583109866523177397376791268026212139294937922503652321242837104808997890085068696254762252533487750382707701733260891890379827507368862833856254720488807999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920368186604783939568001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (570664831012414785122680055186788952871241879824682504554427304536551594123086954736990637885976516100498859102457912602846373238575495405460487388925001728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900725207772050617270272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017 : Int) * 920368186604783939568001 * (570664831012414785122680055186788952871241879824682504554427304536551594123086954736990637885976516100498859102457912602846373238575495405460487388925001728 : Int) = (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017 : Int) * 583109866523177397376791268026212139294937922503652321242837104808997890085068696254762252533487750382707701733260891890379827507368862833856254720488807999 * (900725207772050617270272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))) = N3.frac (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017) (570664831012414785122680055186788952871241879824682504554427304536551594123086954736990637885976516100498859102457912602846373238575495405460487388925001728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (570664831012414785122680055186788952871241879824682504554427304536551594123086954736990637885976516100498859102457912602846373238575495405460487388925001728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285332415506207392561340027593394476435620939912341252277213652268275797061543477368495318942988258050249429551228956301423186619287747702730243694462500864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017 : Int) * (285332415506207392561340027593394476435620939912341252277213652268275797061543477368495318942988258050249429551228956301423186619287747702730243694462500864 : Int) = (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017 : Int) * 1 * 570664831012414785122680055186788952871241879824682504554427304536551594123086954736990637885976516100498859102457912602846373238575495405460487388925001728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2)))) = N3.frac (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017) (285332415506207392561340027593394476435620939912341252277213652268275797061543477368495318942988258050249429551228956301423186619287747702730243694462500864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G028082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G028082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G028082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819204804223 : Int) * 549755813888 - (409602402111 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G028082F04LogUp - q11EdgeS000G028082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819204804222 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409602402111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819204804222 : Int) = (1 : Int) * 1099511627776 * (409602402111 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082F04LogUp - q11EdgeS000G028082F04LogDown) / q11EdgeS000G028082F04LogDown) = N3.frac (1) (819204804222) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285332415506207392561340027593394476435620939912341252277213652268275797061543477368495318942988258050249429551228956301423186619287747702730243694462500864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-646046089018199342965757933201919907344206530655023625748030977501579593706793673469773375598412814118532749184300290897032209333938392 : Int) * 285332415506207392561340027593394476435620939912341252277213652268275797061543477368495318942988258050249429551228956301423186619287747702730243694462500864 - (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017 : Int) * 2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535) * (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 : Int) = (-13854999948024558977921969836793817953459218240019266222565318267101374184208462009084763305024251372299724930901041858593649937106040315752938758312648376677 : Int) * 2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 * 285332415506207392561340027593394476435620939912341252277213652268275797061543477368495318942988258050249429551228956301423186619287747702730243694462500864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))))) = N3.frac (-13854999948024558977921969836793817953459218240019266222565318267101374184208462009084763305024251372299724930901041858593649937106040315752938758312648376677) (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13854999948024558977921969836793817953459218240019266222565318267101374184208462009084763305024251372299724930901041858593649937106040315752938758312648376677 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560) * (4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 : Int) = (17351587847629265843876215284350196550338735470011643389116344007158958065366234400401974063897758232140705440179906363924412699858812296024730533497640146334046741298498987 : Int) * 47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))))) + ((q11EdgeS000G028082F04LogK : Rat) * L2.lo)) = N3.frac (17351587847629265843876215284350196550338735470011643389116344007158958065366234400401974063897758232140705440179906363924412699858812296024730533497640146334046741298498987) (4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285332415506207392561340027593394476435620939912341252277213652268275797061543477368495318942988258050249429551228956301423186619287747702730243694462500864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-646046089018199342965757933201919907344206530655023625748030977501579593706793673469773375598412814118532749184300290897032209333938392 : Int) * 285332415506207392561340027593394476435620939912341252277213652268275797061543477368495318942988258050249429551228956301423186619287747702730243694462500864 + (8050961803907724287635509045025619095784184688395936984732488495649105828565906809190739043473386280213859906587932962857473895485324673079534017 : Int) * 2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535) * (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 : Int) = (-13854999945367741582632420821874099968600763938410485275394659062139652980644257085658014057991307487953507458430468089419632059363073930242781616196402151067 : Int) * 2195290664007298863365312716195645076870364127435947774539847478094966493112643371334057947496687219449004566353358026434152871202836535 * 285332415506207392561340027593394476435620939912341252277213652268275797061543477368495318942988258050249429551228956301423186619287747702730243694462500864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))))) = N3.frac (-13854999945367741582632420821874099968600763938410485275394659062139652980644257085658014057991307487953507458430468089419632059363073930242781616196402151067) (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819204804222 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13854999945367741582632420821874099968600763938410485275394659062139652980644257085658014057991307487953507458430468089419632059363073930242781616196402151067 : Int) * 819204804222 + (1 : Int) * 47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560) * (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 : Int) = (-13854999945310271401408036986912106882936012851825911591835351042169137924691519821078145943559362571988755265358470224263107352600018447854785071585299922587 : Int) * 47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 * 819204804222 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))))) + ((q11EdgeS000G028082F04LogUp - q11EdgeS000G028082F04LogDown) / q11EdgeS000G028082F04LogDown)) = N3.frac (-13854999945310271401408036986912106882936012851825911591835351042169137924691519821078145943559362571988755265358470224263107352600018447854785071585299922587) (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13854999945310271401408036986912106882936012851825911591835351042169137924691519821078145943559362571988755265358470224263107352600018447854785071585299922587 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560) * (4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 : Int) = (17351587847888120478809344780088498436817057691339502806307013253398186704899409268389817615586507244411230421802233215750154421943023505764087780037752005113544168405119573 : Int) * 47079848558524219772621104552910088611877455085536306625740252624265506515154673765801727625593062578291155875952777789734825792182478370950490209586312642560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))))) + ((q11EdgeS000G028082F04LogUp - q11EdgeS000G028082F04LogDown) / q11EdgeS000G028082F04LogDown)) + ((q11EdgeS000G028082F04LogK : Rat) * L2.hi)) = N3.frac (17351587847888120478809344780088498436817057691339502806307013253398186704899409268389817615586507244411230421802233215750154421943023505764087780037752005113544168405119573) (4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249168037093 : Int) * 4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 ≤ (17351587847629265843876215284350196550338735470011643389116344007158958065366234400401974063897758232140705440179906363924412699858812296024730533497640146334046741298498987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580004555691051717507337913743604656034798931130500829617438057314425215378650743633397822622458744484899862286210549902690006140839589736535201540363574380985101857062912 rfl
  have hInt115 : (17351587847629265843876215284350196550338735470011643389116344007158958065366234400401974063897758232140705440179906363924412699858812296024730533497640146334046741298498987 : Int) * 1099511627776 < ((4249168037093 : Int)+1) * 4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3909879683364984256291519255685229173070335564178976654679384740867633740305503172325171477608813245174519757841732278250426772441016028830978284328692425619014898142937087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))))) + ((q11EdgeS000G028082F04LogK : Rat) * L2.lo))) = N3.frac (4249168037093) 1099511627776 := root129_rdn_cert (4249168037093 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249168037157 : Int)-1) * 4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 < (17351587847888120478809344780088498436817057691339502806307013253398186704899409268389817615586507244411230421802233215750154421943023505764087780037752005113544168405119573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2330978507848230137197698351598703132038177699636839210234849531603754861844731335565152094729443605578545909860650723624807524990766455282919515556088307585291521148059647 rfl
  have hInt119 : (17351587847888120478809344780088498436817057691339502806307013253398186704899409268389817615586507244411230421802233215750154421943023505764087780037752005113544168405119573 : Int) * 1099511627776 ≤ (4249168037157 : Int) * 4489884239056035973798857169428833829105134495309477484296822798182058955684153915958569300231271989659419620127942828153116778581855618567513485869056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158905731207805836601158817830130697066956795672638274061973266578304093839422580393417205501828384080873710267292104528309253591089163284593970312967692414708478851940352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))))) + ((q11EdgeS000G028082F04LogUp - q11EdgeS000G028082F04LogDown) / q11EdgeS000G028082F04LogDown)) + ((q11EdgeS000G028082F04LogK : Rat) * L2.hi))) = N3.frac (4249168037157) 1099511627776 := root129_rup_cert (4249168037157 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082F04LogPositive.lo = N3.frac (4249168037093) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G028082F04LogPositive.hi = N3.frac (4249168037157) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249168037093 : Int) * 1099511627776 = (4249168037093 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))))) + ((q11EdgeS000G028082F04LogK : Rat) * L2.lo))) = q11EdgeS000G028082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249168037157 : Int) * 1099511627776 = (4249168037157 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082F04LogY * q11EdgeS000G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F04LogY) * q11EdgeS000G028082F04LogP6) / ((1 : Rat) - (q11EdgeS000G028082F04LogY ^ 2))))) + ((q11EdgeS000G028082F04LogUp - q11EdgeS000G028082F04LogDown) / q11EdgeS000G028082F04LogDown)) + ((q11EdgeS000G028082F04LogK : Rat) * L2.hi))) = q11EdgeS000G028082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082F04LogValue : QI := ⟨((4249168037093 : Rat) / 1099511627776), ((4249168037157 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082F04LogValue_exact : logI q11EdgeS000G028082F04LogArgument = q11EdgeS000G028082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082F04LogArgument q11EdgeS000G028082F04LogK q11EdgeS000G028082F04LogPositive q11EdgeS000G028082F04LogValue q11EdgeS000G028082F04LogK_exact q11EdgeS000G028082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F04LogArgument = N3.frac (1193239754069090561031284096950068142135038761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (1193239754069090561031284096950068142135038761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193239754069090561031284096950068142135038760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F04LogPositive.lo = N3.frac (4249168037093) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082F04LogPositive.hi = N3.frac (4249168037157) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082F04LogValue.lo = N3.frac (4249168037093) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082F04LogValue.hi = N3.frac (4249168037157) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249168037093 : Int) * 1099511627776 = (4249168037093 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082F04LogPositive.lo = q11EdgeS000G028082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249168037157 : Int) * 1099511627776 = (4249168037157 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082F04LogPositive.hi = q11EdgeS000G028082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082F04AtanMagnitude : Rat := ((34542395544496761493069 : Rat) / 250328018050000000000)
def q11EdgeS000G028082F04AtanReduced : Rat := ((250328018050000000000 : Rat) / 34542395544496761493069)
def q11EdgeS000G028082F04AtanRatio : Rat := ((250328018050000000000 : Rat) / 34542395544496761493069)
def q11EdgeS000G028082F04AtanDown : Rat := ((7968137769 : Rat) / 1099511627776)
def q11EdgeS000G028082F04AtanUp : Rat := ((3984068885 : Rat) / 549755813888)
def q11EdgeS000G028082F04AtanIndex : Nat := 0
theorem q11EdgeS000G028082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082F04AtanArgument = q11EdgeS000G028082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082F04AtanArgument = N3.frac (34542395544496761493069) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (34542395544496761493069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34542395544496761493069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082F04AtanMagnitude = N3.frac (34542395544496761493069) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34542395544496761493069 : Int) * 250328018050000000000 = (34542395544496761493069 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082F04AtanArgument = q11EdgeS000G028082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082F04AtanMagnitude = q11EdgeS000G028082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G028082F04AtanMagnitude = N3.frac (34542395544496761493069) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (34542395544496761493069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34292067526446761493068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (34542395544496761493069 : Int) = (250328018050000000000 : Int) * 1 * (34542395544496761493069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082F04AtanMagnitude) = N3.frac (250328018050000000000) (34542395544496761493069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082F04AtanReduced = N3.frac (250328018050000000000) (34542395544496761493069) := rfl
  have hInt14 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 34542395544496761493069 = (250328018050000000000 : Int) * 34542395544496761493069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082F04AtanMagnitude) = q11EdgeS000G028082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082F04AtanIndex_exact : atIdx q11EdgeS000G028082F04AtanReduced = q11EdgeS000G028082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G028082F04AtanReduced = N3.frac (250328018050000000000) (34542395544496761493069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34542395544496761493069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34542395544496761493068 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 34542395544496761493069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32539771400096761493068 rfl
  have hBridge13 : q11EdgeS000G028082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082F04AtanIndex]
theorem q11EdgeS000G028082F04AtanRatio_exact : (q11EdgeS000G028082F04AtanReduced - (q11EdgeS000G028082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082F04AtanReduced * ((q11EdgeS000G028082F04AtanIndex : Rat) / 4)) = q11EdgeS000G028082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G028082F04AtanReduced = N3.frac (250328018050000000000) (34542395544496761493069) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 34542395544496761493069) * (34542395544496761493069 : Int) = (250328018050000000000 : Int) * 34542395544496761493069 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082F04AtanReduced - ((q11EdgeS000G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (34542395544496761493069) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34542395544496761493069 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082F04AtanReduced * ((q11EdgeS000G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082F04AtanReduced * ((q11EdgeS000G028082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (34542395544496761493069 : Int) = (250328018050000000000 : Int) * 34542395544496761493069 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F04AtanReduced - ((q11EdgeS000G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F04AtanReduced * ((q11EdgeS000G028082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (34542395544496761493069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082F04AtanRatio = N3.frac (250328018050000000000) (34542395544496761493069) := rfl
  have hInt35 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34542395544496761493069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 34542395544496761493069 = (250328018050000000000 : Int) * 34542395544496761493069 := rfl
  have hBridge38 : ((q11EdgeS000G028082F04AtanReduced - ((q11EdgeS000G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F04AtanReduced * ((q11EdgeS000G028082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082F04AtanDown_exact : rdn q11EdgeS000G028082F04AtanRatio = q11EdgeS000G028082F04AtanDown := by
  have hBridge1 : q11EdgeS000G028082F04AtanRatio = N3.frac (250328018050000000000) (34542395544496761493069) := rfl
  have hInt2 : 0 < (34542395544496761493069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7968137769 : Int) * 34542395544496761493069 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34253444005692069376939 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((7968137769 : Int)+1) * 34542395544496761493069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288951538804692116129 rfl
  have hBridge5 : (rdn q11EdgeS000G028082F04AtanRatio) = N3.frac (7968137769) 1099511627776 := root129_rdn_cert (7968137769 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7968137769 : Int) * 1099511627776 = (7968137769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082F04AtanRatio) = q11EdgeS000G028082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082F04AtanUp_exact : rup q11EdgeS000G028082F04AtanRatio = q11EdgeS000G028082F04AtanUp := by
  have hBridge1 : q11EdgeS000G028082F04AtanRatio = N3.frac (250328018050000000000) (34542395544496761493069) := rfl
  have hInt2 : 0 < (34542395544496761493069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7968137770 : Int)-1) * 34542395544496761493069 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34253444005692069376938 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (7968137770 : Int) * 34542395544496761493069 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288951538804692116130 rfl
  have hBridge5 : (rup q11EdgeS000G028082F04AtanRatio) = N3.frac (7968137770) 1099511627776 := root129_rup_cert (7968137770 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F04AtanUp = N3.frac (3984068885) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7968137770 : Int) * 549755813888 = (3984068885 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082F04AtanRatio) = q11EdgeS000G028082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082F04AtanH0 : Rat := ((994148799504404867420342348879518286083888875798679159676613579834557647051562844509782258903682253931900942617155455650157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G028082F04AtanH1 : Rat := ((822329096389125776980983529202932402944227461750447092654527925051174311748303685022849329341196969 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G028082F04AtanH2 : Rat := ((136042120607727915245644127379386076543413103202224441050098018648905916877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G028082F04AtanH3 : Rat := ((16075861347142031329495928923605607482098970643175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G028082F04AtanH4 : Rat := ((13297612594785369043091687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G028082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F04AtanP1 : Rat := ((63491219505764297361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G028082F04AtanP2 : Rat := ((4031134954329144788054270603066031564321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G028082F04AtanP3 : Rat := ((255941674242670867564709017598830919406266383714458242056881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G028082F04AtanP4 : Rat := ((16250049020014236236213320045491569534287912269304638572525828078612678360191041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G028082F04AtanP5 : Rat := ((1031735429309153880680462449950890240072262068301407731684556269387130255147676208477290525092142801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G028082F04AtanP6 : Rat := ((65506140614141452209977008538889035037347198030497867140991473200093701292756355084470420127703627905854762529639448161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G028082F04AtanH6_exact : hsum (-q11EdgeS000G028082F04AtanDown ^ 2) 6 0 = q11EdgeS000G028082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge8 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (-63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082F04AtanH5_exact : hsum (-q11EdgeS000G028082F04AtanDown ^ 2) 5 1 = q11EdgeS000G028082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge8 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (-63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-63491219505764297361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH6)) = q11EdgeS000G028082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F04AtanDown ^ 2) 5 0 q11EdgeS000G028082F04AtanH6 q11EdgeS000G028082F04AtanH5 q11EdgeS000G028082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_239b8a9588f7ae54 : q11EdgeS000G028082F04AtanH4 = N3.frac (13297612594785369043091687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanH4_exact : hsum (-q11EdgeS000G028082F04AtanDown ^ 2) 4 2 = q11EdgeS000G028082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge8 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (-63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F04AtanH4 = N3.frac (13297612594785369043091687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_239b8a9588f7ae54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63491219505764297361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-63491219505764297361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH5) = N3.frac (-63491219505764297361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-63491219505764297361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297612594785369043091687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH5)) = N3.frac (13297612594785369043091687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297612594785369043091687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297612594785369043091687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH5)) = q11EdgeS000G028082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F04AtanDown ^ 2) 4 1 q11EdgeS000G028082F04AtanH5 q11EdgeS000G028082F04AtanH4 q11EdgeS000G028082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_88a9cd4ab77f5065 : q11EdgeS000G028082F04AtanH3 = N3.frac (16075861347142031329495928923605607482098970643175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanH3_exact : hsum (-q11EdgeS000G028082F04AtanDown ^ 2) 3 3 = q11EdgeS000G028082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge8 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (-63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F04AtanH3 = N3.frac (16075861347142031329495928923605607482098970643175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88a9cd4ab77f5065
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F04AtanH4 = N3.frac (13297612594785369043091687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_239b8a9588f7ae54
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63491219505764297361 : Int) * (13297612594785369043091687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-93809071128681534943462324786533445183904223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH4) = N3.frac (-93809071128681534943462324786533445183904223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-93809071128681534943462324786533445183904223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075861347142031329495928923605607482098970643175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH4)) = N3.frac (16075861347142031329495928923605607482098970643175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075861347142031329495928923605607482098970643175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075861347142031329495928923605607482098970643175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH4)) = q11EdgeS000G028082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F04AtanDown ^ 2) 3 2 q11EdgeS000G028082F04AtanH4 q11EdgeS000G028082F04AtanH3 q11EdgeS000G028082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_83aca7caa53dd454 : q11EdgeS000G028082F04AtanH2 = N3.frac (136042120607727915245644127379386076543413103202224441050098018648905916877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanH2_exact : hsum (-q11EdgeS000G028082F04AtanDown ^ 2) 2 4 = q11EdgeS000G028082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge8 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (-63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F04AtanH2 = N3.frac (136042120607727915245644127379386076543413103202224441050098018648905916877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83aca7caa53dd454
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F04AtanH3 = N3.frac (16075861347142031329495928923605607482098970643175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88a9cd4ab77f5065
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-63491219505764297361 : Int) * (16075861347142031329495928923605607482098970643175 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1020676041535626453956035563729835060631371439643745053131770125161175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH3) = N3.frac (-1020676041535626453956035563729835060631371439643745053131770125161175) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1020676041535626453956035563729835060631371439643745053131770125161175 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136042120607727915245644127379386076543413103202224441050098018648905916877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH3)) = N3.frac (136042120607727915245644127379386076543413103202224441050098018648905916877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136042120607727915245644127379386076543413103202224441050098018648905916877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136042120607727915245644127379386076543413103202224441050098018648905916877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH3)) = q11EdgeS000G028082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F04AtanDown ^ 2) 2 3 q11EdgeS000G028082F04AtanH3 q11EdgeS000G028082F04AtanH2 q11EdgeS000G028082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_802b96468309e1ed : q11EdgeS000G028082F04AtanH1 = N3.frac (822329096389125776980983529202932402944227461750447092654527925051174311748303685022849329341196969) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanH1_exact : hsum (-q11EdgeS000G028082F04AtanDown ^ 2) 1 5 = q11EdgeS000G028082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge8 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (-63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F04AtanH1 = N3.frac (822329096389125776980983529202932402944227461750447092654527925051174311748303685022849329341196969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_802b96468309e1ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F04AtanH2 = N3.frac (136042120607727915245644127379386076543413103202224441050098018648905916877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83aca7caa53dd454
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-63491219505764297361 : Int) * (136042120607727915245644127379386076543413103202224441050098018648905916877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-8637480141534913699942557448387059271259785621407925027697986793427559080975578663691376461597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH2) = N3.frac (-8637480141534913699942557448387059271259785621407925027697986793427559080975578663691376461597) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-8637480141534913699942557448387059271259785621407925027697986793427559080975578663691376461597 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822329096389125776980983529202932402944227461750447092654527925051174311748303685022849329341196969 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH2)) = N3.frac (822329096389125776980983529202932402944227461750447092654527925051174311748303685022849329341196969) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822329096389125776980983529202932402944227461750447092654527925051174311748303685022849329341196969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822329096389125776980983529202932402944227461750447092654527925051174311748303685022849329341196969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH2)) = q11EdgeS000G028082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F04AtanDown ^ 2) 1 4 q11EdgeS000G028082F04AtanH2 q11EdgeS000G028082F04AtanH1 q11EdgeS000G028082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fac708906bedb2ee : q11EdgeS000G028082F04AtanH0 = N3.frac (994148799504404867420342348879518286083888875798679159676613579834557647051562844509782258903682253931900942617155455650157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanH0_exact : hsum (-q11EdgeS000G028082F04AtanDown ^ 2) 0 6 = q11EdgeS000G028082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge8 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (-63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F04AtanH0 = N3.frac (994148799504404867420342348879518286083888875798679159676613579834557647051562844509782258903682253931900942617155455650157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fac708906bedb2ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F04AtanH1 = N3.frac (822329096389125776980983529202932402944227461750447092654527925051174311748303685022849329341196969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_802b96468309e1ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-63491219505764297361 : Int) * (822329096389125776980983529202932402944227461750447092654527925051174311748303685022849329341196969 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-17403559054939597186532341641285533047854440571892763190272433591687424921015422631202109170811170921778592352329299603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH1) = N3.frac (-17403559054939597186532341641285533047854440571892763190272433591687424921015422631202109170811170921778592352329299603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-17403559054939597186532341641285533047854440571892763190272433591687424921015422631202109170811170921778592352329299603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994148799504404867420342348879518286083888875798679159676613579834557647051562844509782258903682253931900942617155455650157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH1)) = N3.frac (994148799504404867420342348879518286083888875798679159676613579834557647051562844509782258903682253931900942617155455650157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994148799504404867420342348879518286083888875798679159676613579834557647051562844509782258903682253931900942617155455650157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994148799504404867420342348879518286083888875798679159676613579834557647051562844509782258903682253931900942617155455650157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F04AtanDown ^ 2)) * q11EdgeS000G028082F04AtanH1)) = q11EdgeS000G028082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F04AtanDown ^ 2) 0 5 q11EdgeS000G028082F04AtanH1 q11EdgeS000G028082F04AtanH0 q11EdgeS000G028082F04AtanH1_exact hBridge33
theorem q11EdgeS000G028082F04AtanP0_exact : (q11EdgeS000G028082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5450d83b35a55b3c : q11EdgeS000G028082F04AtanP1 = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanP1_exact : (q11EdgeS000G028082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G028082F04AtanP1 = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5450d83b35a55b3c
  have hBridge2 : q11EdgeS000G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge10 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (63491219505764297361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F04AtanP0 * (q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63491219505764297361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (63491219505764297361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F04AtanP0 * (q11EdgeS000G028082F04AtanDown ^ 2)) = q11EdgeS000G028082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04AtanDown ^ 2) 0 q11EdgeS000G028082F04AtanP0 q11EdgeS000G028082F04AtanP1 q11EdgeS000G028082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d31d64265d8e8511 : q11EdgeS000G028082F04AtanP2 = N3.frac (4031134954329144788054270603066031564321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanP2_exact : (q11EdgeS000G028082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G028082F04AtanP2 = N3.frac (4031134954329144788054270603066031564321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d31d64265d8e8511
  have hBridge2 : q11EdgeS000G028082F04AtanP1 = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5450d83b35a55b3c
  have hBridge3 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge10 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63491219505764297361 : Int) * (63491219505764297361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4031134954329144788054270603066031564321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F04AtanP1 * (q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (4031134954329144788054270603066031564321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4031134954329144788054270603066031564321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4031134954329144788054270603066031564321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F04AtanP1 * (q11EdgeS000G028082F04AtanDown ^ 2)) = q11EdgeS000G028082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04AtanDown ^ 2) 1 q11EdgeS000G028082F04AtanP1 q11EdgeS000G028082F04AtanP2 q11EdgeS000G028082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_47fff04fe6919081 : q11EdgeS000G028082F04AtanP3 = N3.frac (255941674242670867564709017598830919406266383714458242056881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanP3_exact : (q11EdgeS000G028082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G028082F04AtanP3 = N3.frac (255941674242670867564709017598830919406266383714458242056881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47fff04fe6919081
  have hBridge2 : q11EdgeS000G028082F04AtanP2 = N3.frac (4031134954329144788054270603066031564321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d31d64265d8e8511
  have hBridge3 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge10 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4031134954329144788054270603066031564321 : Int) * (63491219505764297361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (255941674242670867564709017598830919406266383714458242056881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F04AtanP2 * (q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (255941674242670867564709017598830919406266383714458242056881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255941674242670867564709017598830919406266383714458242056881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (255941674242670867564709017598830919406266383714458242056881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F04AtanP2 * (q11EdgeS000G028082F04AtanDown ^ 2)) = q11EdgeS000G028082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04AtanDown ^ 2) 2 q11EdgeS000G028082F04AtanP2 q11EdgeS000G028082F04AtanP3 q11EdgeS000G028082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_78be84219980b0c8 : q11EdgeS000G028082F04AtanP4 = N3.frac (16250049020014236236213320045491569534287912269304638572525828078612678360191041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanP4_exact : (q11EdgeS000G028082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G028082F04AtanP4 = N3.frac (16250049020014236236213320045491569534287912269304638572525828078612678360191041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78be84219980b0c8
  have hBridge2 : q11EdgeS000G028082F04AtanP3 = N3.frac (255941674242670867564709017598830919406266383714458242056881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47fff04fe6919081
  have hBridge3 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge10 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255941674242670867564709017598830919406266383714458242056881 : Int) * (63491219505764297361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16250049020014236236213320045491569534287912269304638572525828078612678360191041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F04AtanP3 * (q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (16250049020014236236213320045491569534287912269304638572525828078612678360191041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16250049020014236236213320045491569534287912269304638572525828078612678360191041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16250049020014236236213320045491569534287912269304638572525828078612678360191041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F04AtanP3 * (q11EdgeS000G028082F04AtanDown ^ 2)) = q11EdgeS000G028082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04AtanDown ^ 2) 3 q11EdgeS000G028082F04AtanP3 q11EdgeS000G028082F04AtanP4 q11EdgeS000G028082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5b4ceefc29f1691b : q11EdgeS000G028082F04AtanP5 = N3.frac (1031735429309153880680462449950890240072262068301407731684556269387130255147676208477290525092142801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanP5_exact : (q11EdgeS000G028082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G028082F04AtanP5 = N3.frac (1031735429309153880680462449950890240072262068301407731684556269387130255147676208477290525092142801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b4ceefc29f1691b
  have hBridge2 : q11EdgeS000G028082F04AtanP4 = N3.frac (16250049020014236236213320045491569534287912269304638572525828078612678360191041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78be84219980b0c8
  have hBridge3 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge10 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16250049020014236236213320045491569534287912269304638572525828078612678360191041 : Int) * (63491219505764297361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1031735429309153880680462449950890240072262068301407731684556269387130255147676208477290525092142801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F04AtanP4 * (q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (1031735429309153880680462449950890240072262068301407731684556269387130255147676208477290525092142801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1031735429309153880680462449950890240072262068301407731684556269387130255147676208477290525092142801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1031735429309153880680462449950890240072262068301407731684556269387130255147676208477290525092142801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F04AtanP4 * (q11EdgeS000G028082F04AtanDown ^ 2)) = q11EdgeS000G028082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04AtanDown ^ 2) 4 q11EdgeS000G028082F04AtanP4 q11EdgeS000G028082F04AtanP5 q11EdgeS000G028082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_06f0836edb83190f : q11EdgeS000G028082F04AtanP6 = N3.frac (65506140614141452209977008538889035037347198030497867140991473200093701292756355084470420127703627905854762529639448161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanP6_exact : (q11EdgeS000G028082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G028082F04AtanP6 = N3.frac (65506140614141452209977008538889035037347198030497867140991473200093701292756355084470420127703627905854762529639448161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06f0836edb83190f
  have hBridge2 : q11EdgeS000G028082F04AtanP5 = N3.frac (1031735429309153880680462449950890240072262068301407731684556269387130255147676208477290525092142801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b4ceefc29f1691b
  have hBridge3 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7968137769 : Int) * (7968137769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (63491219505764297361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F04AtanDown ^ 2) = (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanDown) := pow_two q11EdgeS000G028082F04AtanDown
  have hBridge10 : (q11EdgeS000G028082F04AtanDown ^ 2) = N3.frac (63491219505764297361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1031735429309153880680462449950890240072262068301407731684556269387130255147676208477290525092142801 : Int) * (63491219505764297361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (65506140614141452209977008538889035037347198030497867140991473200093701292756355084470420127703627905854762529639448161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F04AtanP5 * (q11EdgeS000G028082F04AtanDown ^ 2)) = N3.frac (65506140614141452209977008538889035037347198030497867140991473200093701292756355084470420127703627905854762529639448161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65506140614141452209977008538889035037347198030497867140991473200093701292756355084470420127703627905854762529639448161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (65506140614141452209977008538889035037347198030497867140991473200093701292756355084470420127703627905854762529639448161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F04AtanP5 * (q11EdgeS000G028082F04AtanDown ^ 2)) = q11EdgeS000G028082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F04AtanDown ^ 2) 5 q11EdgeS000G028082F04AtanP5 q11EdgeS000G028082F04AtanP6 q11EdgeS000G028082F04AtanP5_exact hBridge19
def q11EdgeS000G028082F04AtanSeries : QI := ⟨((124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Rat) / (5005 * 2 ^ 520)), ((124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G028082F04AtanShifted : QI := ⟨((124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Rat) / (5005 * 2 ^ 520)), ((124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G028082F04AtanPositive : QI := ⟨((512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G028082F04AtanValue : QI := ⟨((214892603487 : Rat) / 137438953472), ((859570413949 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_09d644af535f660b : q11EdgeS000G028082F04AtanSeries.lo = N3.frac (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f78afee84c88db3b : q11EdgeS000G028082F04AtanSeries.hi = N3.frac (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanSeries_exact : atser q11EdgeS000G028082F04AtanRatio = q11EdgeS000G028082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082F04AtanRatio q11EdgeS000G028082F04AtanDown q11EdgeS000G028082F04AtanUp q11EdgeS000G028082F04AtanH0 q11EdgeS000G028082F04AtanP6 q11EdgeS000G028082F04AtanSeries
    q11EdgeS000G028082F04AtanDown_exact q11EdgeS000G028082F04AtanUp_exact q11EdgeS000G028082F04AtanH0_exact q11EdgeS000G028082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F04AtanDown = N3.frac (7968137769) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082F04AtanUp = N3.frac (3984068885) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082F04AtanH0 = N3.frac (994148799504404867420342348879518286083888875798679159676613579834557647051562844509782258903682253931900942617155455650157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fac708906bedb2ee
  have hBridge7 : q11EdgeS000G028082F04AtanP6 = N3.frac (65506140614141452209977008538889035037347198030497867140991473200093701292756355084470420127703627905854762529639448161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06f0836edb83190f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7968137769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7968137769 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7968137769 : Int) * (994148799504404867420342348879518286083888875798679159676613579834557647051562844509782258903682253931900942617155455650157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (7921514597337056905959467469017064485871182053650405452532406491498035558879329391815470307136567100729828654834458093510420442479733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanH0) = N3.frac (7921514597337056905959467469017064485871182053650405452532406491498035558879329391815470307136567100729828654834458093510420442479733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7968137769 : Int) * (65506140614141452209977008538889035037347198030497867140991473200093701292756355084470420127703627905854762529639448161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (521961953128965360862826320360357225381050534193132469040078205712617915609816039063343939982853080754963709540946068843981692809 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanP6) = N3.frac (521961953128965360862826320360357225381050534193132469040078205712617915609816039063343939982853080754963709540946068843981692809) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (521961953128965360862826320360357225381050534193132469040078205712617915609816039063343939982853080754963709540946068843981692809 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (521961953128965360862826320360357225381050534193132469040078205712617915609816039063343939982853080754963709540946068843981692809 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanP6) / (13 : Rat)) = N3.frac (521961953128965360862826320360357225381050534193132469040078205712617915609816039063343939982853080754963709540946068843981692809) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7921514597337056905959467469017064485871182053650405452532406491498035558879329391815470307136567100729828654834458093510420442479733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (521961953128965360862826320360357225381050534193132469040078205712617915609816039063343939982853080754963709540946068843981692809 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanH0) - ((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanP6) / (13 : Rat))) = N3.frac (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7921514597337056905959467469017064485871182053650405452532406491498035558879329391815470307136567100729828654834458093510420442479733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (521961953128965360862826320360357225381050534193132469040078205712617915609816039063343939982853080754963709540946068843981692809 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (124494805853274359340121135595033842118501492808716911650113421812440118040516712634974586124090469004646831220052902473632343474437960899065504639881380834569 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanH0) + ((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanP6) / (13 : Rat))) = N3.frac (124494805853274359340121135595033842118501492808716911650113421812440118040516712634974586124090469004646831220052902473632343474437960899065504639881380834569) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3984068885 : Int) * 1099511627776 - (7968137769 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G028082F04AtanUp - q11EdgeS000G028082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((124494805853274359340121135595033842118501492808716911650113421812440118040516712634974586124090469004646831220052902473632343474437960899065504639881380834569 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanH0) + ((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F04AtanUp - q11EdgeS000G028082F04AtanDown)) = N3.frac (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082F04AtanSeries.lo = N3.frac (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d644af535f660b
  have hBridge52 : q11EdgeS000G028082F04AtanSeries.hi = N3.frac (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f78afee84c88db3b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanH0) - ((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanP6) / (13 : Rat))) = q11EdgeS000G028082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanH0) + ((q11EdgeS000G028082F04AtanDown * q11EdgeS000G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F04AtanUp - q11EdgeS000G028082F04AtanDown)) = q11EdgeS000G028082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e21a38e17c2b9c85 : q11EdgeS000G028082F04AtanShifted.lo = N3.frac (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cf5604d4e2465cf : q11EdgeS000G028082F04AtanShifted.hi = N3.frac (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanShifted_exact : atanS q11EdgeS000G028082F04AtanReduced = q11EdgeS000G028082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082F04AtanReduced q11EdgeS000G028082F04AtanRatio q11EdgeS000G028082F04AtanIndex q11EdgeS000G028082F04AtanSeries q11EdgeS000G028082F04AtanShifted
    q11EdgeS000G028082F04AtanIndex_exact q11EdgeS000G028082F04AtanRatio_exact q11EdgeS000G028082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F04AtanSeries.lo = N3.frac (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d644af535f660b
  have hBridge5 : q11EdgeS000G028082F04AtanSeries.hi = N3.frac (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f78afee84c88db3b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082F04AtanSeries.lo) = N3.frac (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082F04AtanSeries.hi) = N3.frac (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082F04AtanShifted.lo = N3.frac (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e21a38e17c2b9c85
  have hBridge17 : q11EdgeS000G028082F04AtanShifted.hi = N3.frac (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf5604d4e2465cf
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082F04AtanSeries.lo) = q11EdgeS000G028082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082F04AtanSeries.hi) = q11EdgeS000G028082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5ee11d1d94c48f97 : q11EdgeS000G028082F04AtanPositive.lo = N3.frac (512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f4994b63fd10aa7 : q11EdgeS000G028082F04AtanPositive.hi = N3.frac (512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F04AtanPositive_exact : atanP q11EdgeS000G028082F04AtanMagnitude = q11EdgeS000G028082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082F04AtanMagnitude q11EdgeS000G028082F04AtanReduced q11EdgeS000G028082F04AtanShifted q11EdgeS000G028082F04AtanPositive
    q11EdgeS000G028082F04AtanReduced_exact q11EdgeS000G028082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F04AtanMagnitude = N3.frac (34542395544496761493069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (34542395544496761493069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34292067526446761493068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082F04AtanShifted.lo = N3.frac (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e21a38e17c2b9c85
  have hBridge24 : q11EdgeS000G028082F04AtanShifted.hi = N3.frac (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf5604d4e2465cf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (124494805868898710834452676713098736253616290168988645354151602422490198623441698187767513052792601050479608535707836263894983622029678017340342507839363165449 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F04AtanShifted.hi) = N3.frac (512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (124494805853274359340121135193123138209198164944340644972638358269031206711804711474114367725374673985088481141278068686835471293115904552537031630015477371639 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F04AtanShifted.lo) = N3.frac (512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082F04AtanPositive.lo = N3.frac (512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ee11d1d94c48f97
  have hBridge46 : q11EdgeS000G028082F04AtanPositive.hi = N3.frac (512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f4994b63fd10aa7
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F04AtanShifted.hi) = q11EdgeS000G028082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F04AtanShifted.lo) = q11EdgeS000G028082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082F04AtanValue_exact : atanI q11EdgeS000G028082F04AtanArgument = q11EdgeS000G028082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082F04AtanArgument q11EdgeS000G028082F04AtanMagnitude q11EdgeS000G028082F04AtanPositive q11EdgeS000G028082F04AtanValue
    q11EdgeS000G028082F04AtanMagnitude_exact q11EdgeS000G028082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F04AtanArgument = N3.frac (34542395544496761493069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (34542395544496761493069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34542395544496761493069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F04AtanPositive.lo = N3.frac (512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ee11d1d94c48f97
  have hBridge10 : q11EdgeS000G028082F04AtanPositive.hi = N3.frac (512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f4994b63fd10aa7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1719140827896 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 169586782709605355089619733293819933886024618704224085938879594781113359757279253435177668207268830901416323843750118402118303646281777043950329966106146808901416527748661248 rfl
  have hInt13 : (512322627321459138427147931901948699733839719160914824624485499038544231548421228021340493699557913431105338029127921076600711071651826041708902497804275445329766659059624923 : Int) * 1099511627776 < ((1719140827896 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 158079617140798446098700555358622741250861250104686699488397871165309633262828669508637668034554175229387433237418644705904343733961350800687855645590390791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G028082F04AtanPositive.lo) = N3.frac (1719140827896) 1099511627776 := root129_rdn_cert (1719140827896 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1719140827898 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 169586784510970446853393930219192478737815919147652656708837866782966197616062308089077681051581051461442225303064791907819201165963169068433239352490909887319828135344603135 rfl
  have hInt17 : (512322627321757149283399215971817929090665150202120305829712341028948400647212068375243544206334362604414180781550372433416295872852686593561945095625899062492754034872013861 : Int) * 1099511627776 ≤ (1719140827898 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158079615339433354334926358433250196399069949661258128718439599163456795404045614854737655190241954669361531778103971200203446214279958776204946259205627712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G028082F04AtanPositive.hi) = N3.frac (1719140827898) 1099511627776 := root129_rup_cert (1719140827898 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082F04AtanValue.lo = N3.frac (214892603487) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G028082F04AtanValue.hi = N3.frac (859570413949) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719140827896 : Int) * 137438953472 = (214892603487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082F04AtanPositive.lo) = q11EdgeS000G028082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719140827898 : Int) * 549755813888 = (859570413949 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082F04AtanPositive.hi) = q11EdgeS000G028082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082F04 : EV := ⟨⟨((3582168312187 : Rat) / 549755813888), ((1791084156149 : Rat) / 274877906944)⟩, ⟨((4249168037093 : Rat) / 2199023255552), ((4249168037157 : Rat) / 2199023255552)⟩, ⟨((214892603487 : Rat) / 137438953472), ((859570413949 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G028082F04AtU_exact : edge q11EdgeS000G028082F04U q11EdgeS000G028082Y = q11EdgeS000G028082F04 := by
  refine q11Edge082_exact q11EdgeS000G028082F04U q11EdgeS000G028082Y q11EdgeS000G028082F04LogArgument q11EdgeS000G028082F04AtanArgument q11EdgeS000G028082F04LogValue q11EdgeS000G028082F04AtanValue q11EdgeS000G028082F04
    q11EdgeS000G028082F04LogArgument_exact q11EdgeS000G028082F04AtanArgument_exact q11EdgeS000G028082F04LogValue_exact q11EdgeS000G028082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F04U = N3.frac (34542395544496761493069) (5002389890224093405000) := rfl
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
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (34542395544496761493069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34542395544496761493069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082F04LogValue.lo = N3.frac (4249168037093) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082F04LogValue.hi = N3.frac (4249168037157) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249168037093 : Int) * (2199023255552 : Int) = (4249168037093 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.lo) = N3.frac (4249168037093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249168037157 : Int) * (2199023255552 : Int) = (4249168037157 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.hi) = N3.frac (4249168037157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082F04AtanValue.lo = N3.frac (214892603487) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G028082F04AtanValue.hi = N3.frac (859570413949) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249168037093 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050144781541 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050144781541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34542395544496761493069 : Int) * (2050144781541 : Int) * (11000371701940997778290832834560000 : Int) = (70816911967475124835989925990639329 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.lo) - (1 : Rat))) = N3.frac (70816911967475124835989925990639329) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074255049017675564286214144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (214892603487 : Int) * (1074255049017675564286214144 : Int) = (84052561757039420219296875 : Int) * 1000477978044818681 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082F04AtanValue.lo) = N3.frac (84052561757039420219296875) (1074255049017675564286214144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074255049017675564286214144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70816911967475124835989925990639329 : Int) * 1074255049017675564286214144 + (84052561757039420219296875 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (71677610199867208499035525990639329 : Int) * 11000371701940997778290832834560000 * 1074255049017675564286214144 := rfl
  have hBridge57 : ((q11EdgeS000G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F04AtanValue.lo)) = N3.frac (71677610199867208499035525990639329) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249168037157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050144781605 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050144781605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2200074340388199555658166566912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34542395544496761493069 : Int) * (2050144781605 : Int) * (2200074340388199555658166566912000 : Int) = (14163382393937167630167543745239149 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.hi) - (1 : Rat))) = N3.frac (14163382393937167630167543745239149) (2200074340388199555658166566912000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (859570413949 : Int) * (4297020196070702257144856576 : Int) = (336210247028548818405390625 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082F04AtanValue.hi) = N3.frac (336210247028548818405390625) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2200074340388199555658166566912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2200074340388199555658166566912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14163382393937167630167543745239149 : Int) * 4297020196070702257144856576 + (336210247028548818405390625 : Int) * 2200074340388199555658166566912000) * (2200074340388199555658166566912000 : Int) = (14335522040415784625191103745239149 : Int) * 2200074340388199555658166566912000 * 4297020196070702257144856576 := rfl
  have hBridge77 : ((q11EdgeS000G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F04AtanValue.hi)) = N3.frac (14335522040415784625191103745239149) (2200074340388199555658166566912000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7164336624374 : Int) * 11000371701940997778290832834560000 ≤ (71677610199867208499035525990639329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6373829182153938839491162148962304 rfl
  have hInt80 : (71677610199867208499035525990639329 : Int) * 1099511627776 < ((7164336624374 : Int)+1) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4626542519787058938799670685597695 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F04AtanValue.lo))) = N3.frac (7164336624374) 1099511627776 := root129_rdn_cert (7164336624374 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2200074340388199555658166566912000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7164336624596 : Int)-1) * 2200074340388199555658166566912000 < (14335522040415784625191103745239149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1419526534796638365389434990362623 rfl
  have hInt84 : (14335522040415784625191103745239149 : Int) * 1099511627776 ≤ (7164336624596 : Int) * 2200074340388199555658166566912000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 780547805591561190268731576549376 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F04AtanValue.hi))) = N3.frac (7164336624596) 1099511627776 := root129_rup_cert (7164336624596 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082F04.g.lo = N3.frac (3582168312187) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7164336624374 : Int) * 549755813888 = (3582168312187 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F04AtanValue.lo))) = q11EdgeS000G028082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082F04.g.hi = N3.frac (1791084156149) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7164336624596 : Int) * 274877906944 = (1791084156149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F04AtanValue.hi))) = q11EdgeS000G028082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082F04.l.lo = N3.frac (4249168037093) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249168037093 : Int) * 2199023255552 = (4249168037093 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.lo) = q11EdgeS000G028082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082F04.l.hi = N3.frac (4249168037157) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249168037157 : Int) * 2199023255552 = (4249168037157 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F04LogValue.hi) = q11EdgeS000G028082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082F04.a.lo = N3.frac (214892603487) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214892603487 : Int) * 137438953472 = (214892603487 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G028082F04AtanValue.lo = q11EdgeS000G028082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082F04.a.hi = N3.frac (859570413949) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859570413949 : Int) * 549755813888 = (859570413949 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G028082F04AtanValue.hi = q11EdgeS000G028082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082F04_exact : edge (q11EdgeS000G028082X + frequencyEdge 4) q11EdgeS000G028082Y = q11EdgeS000G028082F04 := by
  rw [q11EdgeS000G028082F04U_exact]
  exact q11EdgeS000G028082F04AtU_exact

end Li2Lean.P0.Q11Data
end
