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
def q11EdgeS000G028082F02U : Rat := ((24537615764048574683069 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082F02LogArgument : Rat := ((602157251500705958639815256099267253795258761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082F02AtanArgument : Rat := ((24537615764048574683069 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082F02U_exact : q11EdgeS000G028082X + frequencyEdge 2 = q11EdgeS000G028082F02U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 2 + (5 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (24537615764048574683069 : Int) * 5002389890224093405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G028082X + frequencyEdge 2) = N3.frac (24537615764048574683069) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082F02U = N3.frac (24537615764048574683069) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24537615764048574683069 : Int) * 5002389890224093405000 = (24537615764048574683069 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X + frequencyEdge 2) = q11EdgeS000G028082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082F02LogArgument_exact : q11EdgeS000G028082F02U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082F02LogArgument := by
  have hBridge1 : q11EdgeS000G028082F02U = N3.frac (24537615764048574683069) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24537615764048574683069 : Int) * (24537615764048574683069 : Int) * (25023904613816217267225568754164494025000000 : Int) = (602094587384085117514012756099267253795258761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082F02U * q11EdgeS000G028082F02U) = N3.frac (602094587384085117514012756099267253795258761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02U ^ 2) = (q11EdgeS000G028082F02U * q11EdgeS000G028082F02U) := pow_two q11EdgeS000G028082F02U
  have hBridge8 : (q11EdgeS000G028082F02U ^ 2) = N3.frac (602094587384085117514012756099267253795258761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((602094587384085117514012756099267253795258761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (602157251500705958639815256099267253795258761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082F02U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (602157251500705958639815256099267253795258761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082F02LogArgument = N3.frac (602157251500705958639815256099267253795258761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602157251500705958639815256099267253795258761 : Int) * 25023904613816217267225568754164494025000000 = (602157251500705958639815256099267253795258761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082F02U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082F02AtanArgument_exact : q11EdgeS000G028082F02U / q11EdgeS000G028082Y = q11EdgeS000G028082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G028082F02U = N3.frac (24537615764048574683069) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24537615764048574683069 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (24537615764048574683069 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082F02U / q11EdgeS000G028082Y) = N3.frac (24537615764048574683069) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082F02AtanArgument = N3.frac (24537615764048574683069) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24537615764048574683069 : Int) * 250328018050000000000 = (24537615764048574683069 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082F02U / q11EdgeS000G028082Y) = q11EdgeS000G028082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082F02LogK : Int := 5
def q11EdgeS000G028082F02LogDown : Rat := ((413404021819 : Rat) / 549755813888)
def q11EdgeS000G028082F02LogUp : Rat := ((826808043639 : Rat) / 1099511627776)
def q11EdgeS000G028082F02LogY : Rat := ((-136351792069 : Rat) / 963159835707)
theorem q11EdgeS000G028082F02LogK_exact : logRed q11EdgeS000G028082F02LogArgument = q11EdgeS000G028082F02LogK := by
  have hBridge1 : q11EdgeS000G028082F02LogArgument = N3.frac (602157251500705958639815256099267253795258761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8785382545317700542977625273376731797262841 : Int) * 602157251500705958639815256099267253795258761 + (-211405129955217446884930700176848062976534925 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082F02LogArgument.num = (602157251500705958639815256099267253795258761 : Int) ∧ q11EdgeS000G028082F02LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (8785382545317700542977625273376731797262841) (-211405129955217446884930700176848062976534925) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602157251500705958639815256099267253795258761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602157251500705958639815256099267253795258761 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602157251500705958639815256099267253795258761 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400382473821059476275609100066631904400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602157251500705958639815256099267253795258761 : Int) * 1 * (400382473821059476275609100066631904400000000 : Int) = (602157251500705958639815256099267253795258761 : Int) * 25023904613816217267225568754164494025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082F02LogArgument / pow2z (4 : Int)) = N3.frac (602157251500705958639815256099267253795258761) (400382473821059476275609100066631904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400382473821059476275609100066631904400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400382473821059476275609100066631904399999999 rfl
  have hInt41 : (4 : Int) * 400382473821059476275609100066631904400000000 < (602157251500705958639815256099267253795258761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204941859217879970817009368031274143785776282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G028082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G028082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602157251500705958639815256099267253795258761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G028082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G028082F02LogDown_exact : rdn (q11EdgeS000G028082F02LogArgument / pow2z q11EdgeS000G028082F02LogK) = q11EdgeS000G028082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F02LogArgument = N3.frac (602157251500705958639815256099267253795258761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800764947642118952551218200133263808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602157251500705958639815256099267253795258761 : Int) * 1 * (800764947642118952551218200133263808800000000 : Int) = (602157251500705958639815256099267253795258761 : Int) * 25023904613816217267225568754164494025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F02LogArgument / pow2z q11EdgeS000G028082F02LogK) = N3.frac (602157251500705958639815256099267253795258761) (800764947642118952551218200133263808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800764947642118952551218200133263808800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826808043638 : Int) * 800764947642118952551218200133263808800000000 ≤ (602157251500705958639815256099267253795258761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797555269451334071780249819601785723834945536 rfl
  have hInt18 : (602157251500705958639815256099267253795258761 : Int) * 1099511627776 < ((826808043638 : Int)+1) * 800764947642118952551218200133263808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3209678190784880770968380531478084965054463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082F02LogArgument / pow2z q11EdgeS000G028082F02LogK)) = N3.frac (826808043638) 1099511627776 := root129_rdn_cert (826808043638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F02LogDown = N3.frac (413404021819) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826808043638 : Int) * 549755813888 = (413404021819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082F02LogArgument / pow2z q11EdgeS000G028082F02LogK)) = q11EdgeS000G028082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F02LogUp_exact : rup (q11EdgeS000G028082F02LogArgument / pow2z q11EdgeS000G028082F02LogK) = q11EdgeS000G028082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F02LogArgument = N3.frac (602157251500705958639815256099267253795258761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800764947642118952551218200133263808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602157251500705958639815256099267253795258761 : Int) * 1 * (800764947642118952551218200133263808800000000 : Int) = (602157251500705958639815256099267253795258761 : Int) * 25023904613816217267225568754164494025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F02LogArgument / pow2z q11EdgeS000G028082F02LogK) = N3.frac (602157251500705958639815256099267253795258761) (800764947642118952551218200133263808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800764947642118952551218200133263808800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826808043639 : Int)-1) * 800764947642118952551218200133263808800000000 < (602157251500705958639815256099267253795258761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797555269451334071780249819601785723834945535 rfl
  have hInt18 : (602157251500705958639815256099267253795258761 : Int) * 1099511627776 ≤ (826808043639 : Int) * 800764947642118952551218200133263808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3209678190784880770968380531478084965054464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082F02LogArgument / pow2z q11EdgeS000G028082F02LogK)) = N3.frac (826808043639) 1099511627776 := root129_rup_cert (826808043639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F02LogUp = N3.frac (826808043639) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826808043639 : Int) * 1099511627776 = (826808043639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082F02LogArgument / pow2z q11EdgeS000G028082F02LogK)) = q11EdgeS000G028082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F02LogY_exact : logCoordinate q11EdgeS000G028082F02LogDown = q11EdgeS000G028082F02LogY := by
  have hBridge1 : q11EdgeS000G028082F02LogDown = N3.frac (413404021819) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413404021819 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136351792069 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082F02LogDown - (1 : Rat)) = N3.frac (-136351792069) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413404021819 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963159835707 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082F02LogDown + (1 : Rat)) = N3.frac (963159835707) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136351792069 : Int) * 549755813888 * (963159835707 : Int) = (-136351792069 : Int) * 549755813888 * (963159835707 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082F02LogDown - (1 : Rat)) / (q11EdgeS000G028082F02LogDown + (1 : Rat))) = N3.frac (-136351792069) (963159835707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082F02LogDown = ((q11EdgeS000G028082F02LogDown - (1 : Rat)) / (q11EdgeS000G028082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082F02LogDown = N3.frac (-136351792069) (963159835707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt23 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136351792069 : Int) * 963159835707 = (-136351792069 : Int) * 963159835707 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082F02LogDown = q11EdgeS000G028082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082F02LogH0 : Rat := ((266299989076349772505921109709969730524351413658960949780812760080395568570014512489773294552263141777698687453890098116268 : Rat) / 264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865)
def q11EdgeS000G028082F02LogH1 : Rat := ((96203872887517910213585955969394309035416895830752793540163863708136490838418502995857055520698923 : Rat) / 285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385)
def q11EdgeS000G028082F02LogH2 : Rat := ((62366436844310409194288534719130806177013035767890123928409672382763767648 : Rat) / 307362523629741977598511360871493316692171339532281554214603459862813913865)
def q11EdgeS000G028082F02LogH3 : Rat := ((9616407016239963071644557336804157338153764155975 : Rat) / 66264996759398449272654815294295824968410355495677)
def q11EdgeS000G028082F02LogH4 : Rat := ((1152419095679370872866132 : Rat) / 10204445560310487554088339)
def q11EdgeS000G028082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F02LogP1 : Rat := ((18591811200427811300761 : Rat) / 927676869119135232189849)
def q11EdgeS000G028082F02LogP2 : Rat := ((345655443712353013866132879155458818799179121 : Rat) / 860584373498681159385127471354491233355978642801)
def q11EdgeS000G028082F02LogP3 : Rat := ((6426360749900169646539826924956794785045715793018200619794042611081 : Rat) / 798344217220109032723406132133748874525120362421510530427541454189127049)
def q11EdgeS000G028082F02LogP4 : Rat := ((119477685767983642668013422446854069760272108503368413151195260159274725680565223442332641 : Rat) / 740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601)
def q11EdgeS000G028082F02LogP5 : Rat := ((2221306576462392793332284928615726741679404336897028747530753500996330931995497263957416608287944137218258439801 : Rat) / 687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249)
def q11EdgeS000G028082F02LogP6 : Rat := ((41298112487857470769739800224143065995102026448529950518075817819259938902492019427118267538922451597013604300164604586490332223988561 : Rat) / 637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401)
theorem q11EdgeS000G028082F02LogH6_exact : hsum (q11EdgeS000G028082F02LogY ^ 2) 6 0 = q11EdgeS000G028082F02LogH6 := by
  have hBridge1 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt2 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge6 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge8 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082F02LogH5_exact : hsum (q11EdgeS000G028082F02LogY ^ 2) 5 1 = q11EdgeS000G028082F02LogH5 := by
  have hBridge1 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt2 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge6 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge8 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18591811200427811300761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927676869119135232189849 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH6)) = q11EdgeS000G028082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 5 0 q11EdgeS000G028082F02LogH6 q11EdgeS000G028082F02LogH5 q11EdgeS000G028082F02LogH6_exact hBridge32
theorem q11EdgeS000G028082F02LogH4_exact : hsum (q11EdgeS000G028082F02LogY ^ 2) 4 2 = q11EdgeS000G028082F02LogH4 := by
  have hBridge1 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt2 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge6 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge8 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F02LogH4 = N3.frac (1152419095679370872866132) (10204445560310487554088339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10204445560310487554088339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18591811200427811300761 : Int) * (1 : Int) * (10204445560310487554088339 : Int) = (18591811200427811300761 : Int) * 927676869119135232189849 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH5) = N3.frac (18591811200427811300761) (10204445560310487554088339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10204445560310487554088339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10204445560310487554088339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10204445560310487554088339 + (18591811200427811300761 : Int) * 9) * (10204445560310487554088339 : Int) = (1152419095679370872866132 : Int) * 9 * 10204445560310487554088339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH5)) = N3.frac (1152419095679370872866132) (10204445560310487554088339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10204445560310487554088339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10204445560310487554088339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1152419095679370872866132 : Int) * 10204445560310487554088339 = (1152419095679370872866132 : Int) * 10204445560310487554088339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH5)) = q11EdgeS000G028082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 4 1 q11EdgeS000G028082F02LogH5 q11EdgeS000G028082F02LogH4 q11EdgeS000G028082F02LogH5_exact hBridge32
theorem q11EdgeS000G028082F02LogH3_exact : hsum (q11EdgeS000G028082F02LogY ^ 2) 3 3 = q11EdgeS000G028082F02LogH3 := by
  have hBridge1 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt2 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge6 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge8 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F02LogH3 = N3.frac (9616407016239963071644557336804157338153764155975) (66264996759398449272654815294295824968410355495677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F02LogH4 = N3.frac (1152419095679370872866132) (10204445560310487554088339) := rfl
  have hInt19 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10204445560310487554088339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9466428108485492753236402184899403566915765070811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18591811200427811300761 : Int) * (1152419095679370872866132 : Int) * (9466428108485492753236402184899403566915765070811 : Int) = (21425558250638616915450735986393395891142726452 : Int) * 927676869119135232189849 * 10204445560310487554088339 := rfl
  have hBridge23 : ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH4) = N3.frac (21425558250638616915450735986393395891142726452) (9466428108485492753236402184899403566915765070811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9466428108485492753236402184899403566915765070811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66264996759398449272654815294295824968410355495677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9466428108485492753236402184899403566915765070811 + (21425558250638616915450735986393395891142726452 : Int) * 7) * (66264996759398449272654815294295824968410355495677 : Int) = (9616407016239963071644557336804157338153764155975 : Int) * 7 * 9466428108485492753236402184899403566915765070811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH4)) = N3.frac (9616407016239963071644557336804157338153764155975) (66264996759398449272654815294295824968410355495677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66264996759398449272654815294295824968410355495677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66264996759398449272654815294295824968410355495677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9616407016239963071644557336804157338153764155975 : Int) * 66264996759398449272654815294295824968410355495677 = (9616407016239963071644557336804157338153764155975 : Int) * 66264996759398449272654815294295824968410355495677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH4)) = q11EdgeS000G028082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 3 2 q11EdgeS000G028082F02LogH4 q11EdgeS000G028082F02LogH3 q11EdgeS000G028082F02LogH4_exact hBridge32
theorem q11EdgeS000G028082F02LogH2_exact : hsum (q11EdgeS000G028082F02LogY ^ 2) 2 4 = q11EdgeS000G028082F02LogH2 := by
  have hBridge1 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt2 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge6 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge8 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F02LogH2 = N3.frac (62366436844310409194288534719130806177013035767890123928409672382763767648) (307362523629741977598511360871493316692171339532281554214603459862813913865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F02LogH3 = N3.frac (9616407016239963071644557336804157338153764155975) (66264996759398449272654815294295824968410355495677) := rfl
  have hInt19 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66264996759398449272654815294295824968410355495677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61472504725948395519702272174298663338434267906456310842920691972562782773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18591811200427811300761 : Int) * (9616407016239963071644557336804157338153764155975 : Int) * (61472504725948395519702272174298663338434267906456310842920691972562782773 : Int) = (178786423672402734917252508966428567715753572286762617097796082040196975 : Int) * 927676869119135232189849 * 66264996759398449272654815294295824968410355495677 := rfl
  have hBridge23 : ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH3) = N3.frac (178786423672402734917252508966428567715753572286762617097796082040196975) (61472504725948395519702272174298663338434267906456310842920691972562782773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61472504725948395519702272174298663338434267906456310842920691972562782773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307362523629741977598511360871493316692171339532281554214603459862813913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61472504725948395519702272174298663338434267906456310842920691972562782773 + (178786423672402734917252508966428567715753572286762617097796082040196975 : Int) * 5) * (307362523629741977598511360871493316692171339532281554214603459862813913865 : Int) = (62366436844310409194288534719130806177013035767890123928409672382763767648 : Int) * 5 * 61472504725948395519702272174298663338434267906456310842920691972562782773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH3)) = N3.frac (62366436844310409194288534719130806177013035767890123928409672382763767648) (307362523629741977598511360871493316692171339532281554214603459862813913865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307362523629741977598511360871493316692171339532281554214603459862813913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307362523629741977598511360871493316692171339532281554214603459862813913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62366436844310409194288534719130806177013035767890123928409672382763767648 : Int) * 307362523629741977598511360871493316692171339532281554214603459862813913865 = (62366436844310409194288534719130806177013035767890123928409672382763767648 : Int) * 307362523629741977598511360871493316692171339532281554214603459862813913865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH3)) = q11EdgeS000G028082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 2 3 q11EdgeS000G028082F02LogH3 q11EdgeS000G028082F02LogH2 q11EdgeS000G028082F02LogH3_exact hBridge32
theorem q11EdgeS000G028082F02LogH1_exact : hsum (q11EdgeS000G028082F02LogY ^ 2) 1 5 = q11EdgeS000G028082F02LogH1 := by
  have hBridge1 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt2 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge6 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge8 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F02LogH1 = N3.frac (96203872887517910213585955969394309035416895830752793540163863708136490838418502995857055520698923) (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F02LogH2 = N3.frac (62366436844310409194288534719130806177013035767890123928409672382763767648) (307362523629741977598511360871493316692171339532281554214603459862813913865) := rfl
  have hInt19 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (307362523629741977598511360871493316692171339532281554214603459862813913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18591811200427811300761 : Int) * (62366436844310409194288534719130806177013035767890123928409672382763767648 : Int) * (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 : Int) = (1159505019052823988405149748022185728556960200917354726871109437588536535496448083313672049580128 : Int) * 927676869119135232189849 * 307362523629741977598511360871493316692171339532281554214603459862813913865 := rfl
  have hBridge23 : ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH2) = N3.frac (1159505019052823988405149748022185728556960200917354726871109437588536535496448083313672049580128) (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 + (1159505019052823988405149748022185728556960200917354726871109437588536535496448083313672049580128 : Int) * 3) * (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 : Int) = (96203872887517910213585955969394309035416895830752793540163863708136490838418502995857055520698923 : Int) * 3 * 285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH2)) = N3.frac (96203872887517910213585955969394309035416895830752793540163863708136490838418502995857055520698923) (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96203872887517910213585955969394309035416895830752793540163863708136490838418502995857055520698923 : Int) * 285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 = (96203872887517910213585955969394309035416895830752793540163863708136490838418502995857055520698923 : Int) * 285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH2)) = q11EdgeS000G028082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 1 4 q11EdgeS000G028082F02LogH2 q11EdgeS000G028082F02LogH1 q11EdgeS000G028082F02LogH2_exact hBridge32
theorem q11EdgeS000G028082F02LogH0_exact : hsum (q11EdgeS000G028082F02LogY ^ 2) 0 6 = q11EdgeS000G028082F02LogH0 := by
  have hBridge1 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt2 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge6 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge8 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F02LogH0 = N3.frac (266299989076349772505921109709969730524351413658960949780812760080395568570014512489773294552263141777698687453890098116268) (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F02LogH1 = N3.frac (96203872887517910213585955969394309035416895830752793540163863708136490838418502995857055520698923) (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385) := rfl
  have hInt19 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18591811200427811300761 : Int) * (96203872887517910213585955969394309035416895830752793540163863708136490838418502995857055520698923 : Int) * (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 : Int) = (1788604241474688927307796706563650587098473292629175608794577361434457522128471907290522537667500050775667202408481780403 : Int) * 927676869119135232189849 * 285133103605395258675542418664116369920579806889506316439878262811643862908766164737630150413356385 := rfl
  have hBridge23 : ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH1) = N3.frac (1788604241474688927307796706563650587098473292629175608794577361434457522128471907290522537667500050775667202408481780403) (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 + (1788604241474688927307796706563650587098473292629175608794577361434457522128471907290522537667500050775667202408481780403 : Int) * 1) * (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 : Int) = (266299989076349772505921109709969730524351413658960949780812760080395568570014512489773294552263141777698687453890098116268 : Int) * 1 * 264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH1)) = N3.frac (266299989076349772505921109709969730524351413658960949780812760080395568570014512489773294552263141777698687453890098116268) (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (266299989076349772505921109709969730524351413658960949780812760080395568570014512489773294552263141777698687453890098116268 : Int) * 264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 = (266299989076349772505921109709969730524351413658960949780812760080395568570014512489773294552263141777698687453890098116268 : Int) * 264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F02LogY ^ 2) * q11EdgeS000G028082F02LogH1)) = q11EdgeS000G028082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 0 5 q11EdgeS000G028082F02LogH1 q11EdgeS000G028082F02LogH0 q11EdgeS000G028082F02LogH1_exact hBridge32
theorem q11EdgeS000G028082F02LogP0_exact : (q11EdgeS000G028082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F02LogP0 := by
  have hBridge1 : q11EdgeS000G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082F02LogP1_exact : (q11EdgeS000G028082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F02LogP1 := by
  have hBridge1 : q11EdgeS000G028082F02LogP1 = N3.frac (18591811200427811300761) (927676869119135232189849) := rfl
  have hBridge2 : q11EdgeS000G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt4 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge8 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge10 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18591811200427811300761 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 1 * 927676869119135232189849 := rfl
  have hBridge15 : (q11EdgeS000G028082F02LogP0 * (q11EdgeS000G028082F02LogY ^ 2)) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18591811200427811300761 : Int) * 927676869119135232189849 = (18591811200427811300761 : Int) * 927676869119135232189849 := rfl
  have hBridge19 : (q11EdgeS000G028082F02LogP0 * (q11EdgeS000G028082F02LogY ^ 2)) = q11EdgeS000G028082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 0 q11EdgeS000G028082F02LogP0 q11EdgeS000G028082F02LogP1 q11EdgeS000G028082F02LogP0_exact hBridge19
theorem q11EdgeS000G028082F02LogP2_exact : (q11EdgeS000G028082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F02LogP2 := by
  have hBridge1 : q11EdgeS000G028082F02LogP2 = N3.frac (345655443712353013866132879155458818799179121) (860584373498681159385127471354491233355978642801) := rfl
  have hBridge2 : q11EdgeS000G028082F02LogP1 = N3.frac (18591811200427811300761) (927676869119135232189849) := rfl
  have hBridge3 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt4 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge8 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge10 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge9.trans hBridge8
  have hInt11 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860584373498681159385127471354491233355978642801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18591811200427811300761 : Int) * (18591811200427811300761 : Int) * (860584373498681159385127471354491233355978642801 : Int) = (345655443712353013866132879155458818799179121 : Int) * 927676869119135232189849 * 927676869119135232189849 := rfl
  have hBridge15 : (q11EdgeS000G028082F02LogP1 * (q11EdgeS000G028082F02LogY ^ 2)) = N3.frac (345655443712353013866132879155458818799179121) (860584373498681159385127471354491233355978642801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860584373498681159385127471354491233355978642801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860584373498681159385127471354491233355978642801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (345655443712353013866132879155458818799179121 : Int) * 860584373498681159385127471354491233355978642801 = (345655443712353013866132879155458818799179121 : Int) * 860584373498681159385127471354491233355978642801 := rfl
  have hBridge19 : (q11EdgeS000G028082F02LogP1 * (q11EdgeS000G028082F02LogY ^ 2)) = q11EdgeS000G028082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 1 q11EdgeS000G028082F02LogP1 q11EdgeS000G028082F02LogP2 q11EdgeS000G028082F02LogP1_exact hBridge19
theorem q11EdgeS000G028082F02LogP3_exact : (q11EdgeS000G028082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F02LogP3 := by
  have hBridge1 : q11EdgeS000G028082F02LogP3 = N3.frac (6426360749900169646539826924956794785045715793018200619794042611081) (798344217220109032723406132133748874525120362421510530427541454189127049) := rfl
  have hBridge2 : q11EdgeS000G028082F02LogP2 = N3.frac (345655443712353013866132879155458818799179121) (860584373498681159385127471354491233355978642801) := rfl
  have hBridge3 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt4 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge8 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge10 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge9.trans hBridge8
  have hInt11 : (860584373498681159385127471354491233355978642801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (798344217220109032723406132133748874525120362421510530427541454189127049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (345655443712353013866132879155458818799179121 : Int) * (18591811200427811300761 : Int) * (798344217220109032723406132133748874525120362421510530427541454189127049 : Int) = (6426360749900169646539826924956794785045715793018200619794042611081 : Int) * 860584373498681159385127471354491233355978642801 * 927676869119135232189849 := rfl
  have hBridge15 : (q11EdgeS000G028082F02LogP2 * (q11EdgeS000G028082F02LogY ^ 2)) = N3.frac (6426360749900169646539826924956794785045715793018200619794042611081) (798344217220109032723406132133748874525120362421510530427541454189127049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798344217220109032723406132133748874525120362421510530427541454189127049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (798344217220109032723406132133748874525120362421510530427541454189127049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6426360749900169646539826924956794785045715793018200619794042611081 : Int) * 798344217220109032723406132133748874525120362421510530427541454189127049 = (6426360749900169646539826924956794785045715793018200619794042611081 : Int) * 798344217220109032723406132133748874525120362421510530427541454189127049 := rfl
  have hBridge19 : (q11EdgeS000G028082F02LogP2 * (q11EdgeS000G028082F02LogY ^ 2)) = q11EdgeS000G028082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 2 q11EdgeS000G028082F02LogP2 q11EdgeS000G028082F02LogP3 q11EdgeS000G028082F02LogP2_exact hBridge19
theorem q11EdgeS000G028082F02LogP4_exact : (q11EdgeS000G028082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F02LogP4 := by
  have hBridge1 : q11EdgeS000G028082F02LogP4 = N3.frac (119477685767983642668013422446854069760272108503368413151195260159274725680565223442332641) (740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601) := rfl
  have hBridge2 : q11EdgeS000G028082F02LogP3 = N3.frac (6426360749900169646539826924956794785045715793018200619794042611081) (798344217220109032723406132133748874525120362421510530427541454189127049) := rfl
  have hBridge3 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt4 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge8 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge10 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge9.trans hBridge8
  have hInt11 : (798344217220109032723406132133748874525120362421510530427541454189127049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6426360749900169646539826924956794785045715793018200619794042611081 : Int) * (18591811200427811300761 : Int) * (740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601 : Int) = (119477685767983642668013422446854069760272108503368413151195260159274725680565223442332641 : Int) * 798344217220109032723406132133748874525120362421510530427541454189127049 * 927676869119135232189849 := rfl
  have hBridge15 : (q11EdgeS000G028082F02LogP3 * (q11EdgeS000G028082F02LogY ^ 2)) = N3.frac (119477685767983642668013422446854069760272108503368413151195260159274725680565223442332641) (740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119477685767983642668013422446854069760272108503368413151195260159274725680565223442332641 : Int) * 740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601 = (119477685767983642668013422446854069760272108503368413151195260159274725680565223442332641 : Int) * 740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601 := rfl
  have hBridge19 : (q11EdgeS000G028082F02LogP3 * (q11EdgeS000G028082F02LogY ^ 2)) = q11EdgeS000G028082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 3 q11EdgeS000G028082F02LogP3 q11EdgeS000G028082F02LogP4 q11EdgeS000G028082F02LogP3_exact hBridge19
theorem q11EdgeS000G028082F02LogP5_exact : (q11EdgeS000G028082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F02LogP5 := by
  have hBridge1 : q11EdgeS000G028082F02LogP5 = N3.frac (2221306576462392793332284928615726741679404336897028747530753500996330931995497263957416608287944137218258439801) (687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249) := rfl
  have hBridge2 : q11EdgeS000G028082F02LogP4 = N3.frac (119477685767983642668013422446854069760272108503368413151195260159274725680565223442332641) (740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601) := rfl
  have hBridge3 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt4 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge8 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge10 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge9.trans hBridge8
  have hInt11 : (740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119477685767983642668013422446854069760272108503368413151195260159274725680565223442332641 : Int) * (18591811200427811300761 : Int) * (687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249 : Int) = (2221306576462392793332284928615726741679404336897028747530753500996330931995497263957416608287944137218258439801 : Int) * 740605463910117555001408879647055506287220277635081341402281202108165877685106921396441949125601 * 927676869119135232189849 := rfl
  have hBridge15 : (q11EdgeS000G028082F02LogP4 * (q11EdgeS000G028082F02LogY ^ 2)) = N3.frac (2221306576462392793332284928615726741679404336897028747530753500996330931995497263957416608287944137218258439801) (687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2221306576462392793332284928615726741679404336897028747530753500996330931995497263957416608287944137218258439801 : Int) * 687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249 = (2221306576462392793332284928615726741679404336897028747530753500996330931995497263957416608287944137218258439801 : Int) * 687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249 := rfl
  have hBridge19 : (q11EdgeS000G028082F02LogP4 * (q11EdgeS000G028082F02LogY ^ 2)) = q11EdgeS000G028082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 4 q11EdgeS000G028082F02LogP4 q11EdgeS000G028082F02LogP5 q11EdgeS000G028082F02LogP4_exact hBridge19
theorem q11EdgeS000G028082F02LogP6_exact : (q11EdgeS000G028082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F02LogP6 := by
  have hBridge1 : q11EdgeS000G028082F02LogP6 = N3.frac (41298112487857470769739800224143065995102026448529950518075817819259938902492019427118267538922451597013604300164604586490332223988561) (637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401) := rfl
  have hBridge2 : q11EdgeS000G028082F02LogP5 = N3.frac (2221306576462392793332284928615726741679404336897028747530753500996330931995497263957416608287944137218258439801) (687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249) := rfl
  have hBridge3 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hInt4 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge8 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge10 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge9.trans hBridge8
  have hInt11 : (687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2221306576462392793332284928615726741679404336897028747530753500996330931995497263957416608287944137218258439801 : Int) * (18591811200427811300761 : Int) * (637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401 : Int) = (41298112487857470769739800224143065995102026448529950518075817819259938902492019427118267538922451597013604300164604586490332223988561 : Int) * 687042558012662554749644968840015792044812832120342270576670604464834054669833871642812394843105562927072779873978224249 * 927676869119135232189849 := rfl
  have hBridge15 : (q11EdgeS000G028082F02LogP5 * (q11EdgeS000G028082F02LogY ^ 2)) = N3.frac (41298112487857470769739800224143065995102026448529950518075817819259938902492019427118267538922451597013604300164604586490332223988561) (637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41298112487857470769739800224143065995102026448529950518075817819259938902492019427118267538922451597013604300164604586490332223988561 : Int) * 637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401 = (41298112487857470769739800224143065995102026448529950518075817819259938902492019427118267538922451597013604300164604586490332223988561 : Int) * 637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401 := rfl
  have hBridge19 : (q11EdgeS000G028082F02LogP5 * (q11EdgeS000G028082F02LogY ^ 2)) = q11EdgeS000G028082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02LogY ^ 2) 5 q11EdgeS000G028082F02LogP5 q11EdgeS000G028082F02LogP6 q11EdgeS000G028082F02LogP5_exact hBridge19
def q11EdgeS000G028082F02LogPositive : QI := ⟨((1748601210941 : Rat) / 549755813888), ((3497202421925 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082F02LogPositive_exact : logPos q11EdgeS000G028082F02LogArgument q11EdgeS000G028082F02LogK = q11EdgeS000G028082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082F02LogArgument q11EdgeS000G028082F02LogK q11EdgeS000G028082F02LogDown q11EdgeS000G028082F02LogUp q11EdgeS000G028082F02LogY q11EdgeS000G028082F02LogH0 q11EdgeS000G028082F02LogP6 q11EdgeS000G028082F02LogPositive
    q11EdgeS000G028082F02LogDown_exact q11EdgeS000G028082F02LogUp_exact q11EdgeS000G028082F02LogY_exact q11EdgeS000G028082F02LogH0_exact q11EdgeS000G028082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F02LogDown = N3.frac (413404021819) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G028082F02LogUp = N3.frac (826808043639) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082F02LogY = N3.frac (-136351792069) (963159835707) := rfl
  have hBridge7 : q11EdgeS000G028082F02LogH0 = N3.frac (266299989076349772505921109709969730524351413658960949780812760080395568570014512489773294552263141777698687453890098116268) (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865) := rfl
  have hBridge8 : q11EdgeS000G028082F02LogP6 = N3.frac (41298112487857470769739800224143065995102026448529950518075817819259938902492019427118267538922451597013604300164604586490332223988561) (637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413404021819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413404021818 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963159835707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963159835706 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136351792069 : Int) * 1 < (0 : Int) * 963159835707 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136351792068 rfl
  have hBridge16 : q11EdgeS000G028082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082F02LogY) = N3.frac (136351792069) (963159835707) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136351792069) (963159835707))
  have hInt18 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136351792069 : Int) * (266299989076349772505921109709969730524351413658960949780812760080395568570014512489773294552263141777698687453890098116268 : Int) * (254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 : Int) = (-36310480738515415546242808222491529592740326296312849903104132588304080288927650475317971747739274361045438453047041683527382922278492 : Int) * 963159835707 * 264511384834875083578613313003406079937252940366331774172018182718961111047886040582482772014595641726923020251481616335865 := rfl
  have hBridge22 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0) = N3.frac (-36310480738515415546242808222491529592740326296312849903104132588304080288927650475317971747739274361045438453047041683527382922278492) (254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36310480738515415546242808222491529592740326296312849903104132588304080288927650475317971747739274361045438453047041683527382922278492 : Int) * (254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 : Int) = (-72620961477030831092485616444983059185480652592625699806208265176608160577855300950635943495478548722090876906094083367054765844556984 : Int) * 1 * 254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) = N3.frac (-72620961477030831092485616444983059185480652592625699806208265176608160577855300950635943495478548722090876906094083367054765844556984) (254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (613873281915093666465554419479540008517580962828620419713023986003545287126727755934001038239282190204720961530287672480934420923110741690620378031231854507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136351792069 : Int) * (41298112487857470769739800224143065995102026448529950518075817819259938902492019427118267538922451597013604300164604586490332223988561 : Int) * (613873281915093666465554419479540008517580962828620419713023986003545287126727755934001038239282190204720961530287672480934420923110741690620378031231854507 : Int) = (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709 : Int) * 963159835707 * 637353489168788635816838078549066040511740475750652438032066310484047962417894893327387710947081881342294626956994496372805363076147532663448401 := rfl
  have hBridge32 : ((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) = N3.frac (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709) (613873281915093666465554419479540008517580962828620419713023986003545287126727755934001038239282190204720961530287672480934420923110741690620378031231854507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963159835707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136351792069 : Int) * (-136351792069 : Int) * (927676869119135232189849 : Int) = (18591811200427811300761 : Int) * 963159835707 * 963159835707 := rfl
  have hBridge37 : (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) = N3.frac (18591811200427811300761) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082F02LogY ^ 2) = (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogY) := pow_two q11EdgeS000G028082F02LogY
  have hBridge39 : (q11EdgeS000G028082F02LogY ^ 2) = N3.frac (18591811200427811300761) (927676869119135232189849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927676869119135232189849 - (18591811200427811300761 : Int) * 1) * (927676869119135232189849 : Int) = (909085057918707420889088 : Int) * 1 * 927676869119135232189849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2)) = N3.frac (909085057918707420889088) (927676869119135232189849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (613873281915093666465554419479540008517580962828620419713023986003545287126727755934001038239282190204720961530287672480934420923110741690620378031231854507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927676869119135232189849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (601570489274387302419467849281413674850873708325482527666252407005194085934351742075906756753350593405577501897693391432243163470566704604148312729173622784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (909085057918707420889088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709 : Int) * 927676869119135232189849 * (601570489274387302419467849281413674850873708325482527666252407005194085934351742075906756753350593405577501897693391432243163470566704604148312729173622784 : Int) = (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709 : Int) * 613873281915093666465554419479540008517580962828620419713023986003545287126727755934001038239282190204720961530287672480934420923110741690620378031231854507 * (909085057918707420889088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))) = N3.frac (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709) (601570489274387302419467849281413674850873708325482527666252407005194085934351742075906756753350593405577501897693391432243163470566704604148312729173622784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (601570489274387302419467849281413674850873708325482527666252407005194085934351742075906756753350593405577501897693391432243163470566704604148312729173622784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (300785244637193651209733924640706837425436854162741263833126203502597042967175871037953378376675296702788750948846695716121581735283352302074156364586811392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709 : Int) * (300785244637193651209733924640706837425436854162741263833126203502597042967175871037953378376675296702788750948846695716121581735283352302074156364586811392 : Int) = (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709 : Int) * 1 * 601570489274387302419467849281413674850873708325482527666252407005194085934351742075906756753350593405577501897693391432243163470566704604148312729173622784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2)))) = N3.frac (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709) (300785244637193651209733924640706837425436854162741263833126203502597042967175871037953378376675296702788750948846695716121581735283352302074156364586811392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G028082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G028082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G028082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826808043639 : Int) * 549755813888 - (413404021819 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G028082F02LogUp - q11EdgeS000G028082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826808043638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413404021819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826808043638 : Int) = (1 : Int) * 1099511627776 * (413404021819 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082F02LogUp - q11EdgeS000G028082F02LogDown) / q11EdgeS000G028082F02LogDown) = N3.frac (1) (826808043638) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (300785244637193651209733924640706837425436854162741263833126203502597042967175871037953378376675296702788750948846695716121581735283352302074156364586811392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (115802319185319555715747560986672132408793188852655386575753588348499861542362710349612050675019989230573669115305977850706808968084090636298550200365922385920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72620961477030831092485616444983059185480652592625699806208265176608160577855300950635943495478548722090876906094083367054765844556984 : Int) * 300785244637193651209733924640706837425436854162741263833126203502597042967175871037953378376675296702788750948846695716121581735283352302074156364586811392 - (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709 : Int) * 254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555) * (115802319185319555715747560986672132408793188852655386575753588348499861542362710349612050675019989230573669115305977850706808968084090636298550200365922385920 : Int) = (-33009315487397359331772042138901561222348873965585665000048850246785639202830690055501470731241662591852962038362091582268283496423488529661918896686391138261 : Int) * 254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 * 300785244637193651209733924640706837425436854162741263833126203502597042967175871037953378376675296702788750948846695716121581735283352302074156364586811392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))))) = N3.frac (-33009315487397359331772042138901561222348873965585665000048850246785639202830690055501470731241662591852962038362091582268283496423488529661918896686391138261) (115802319185319555715747560986672132408793188852655386575753588348499861542362710349612050675019989230573669115305977850706808968084090636298550200365922385920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (115802319185319555715747560986672132408793188852655386575753588348499861542362710349612050675019989230573669115305977850706808968084090636298550200365922385920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2208753951746359934153510303243105552841056611111743670954772726984021406981710631363144887447738442050431616121406132711540393220598042226763729102438400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-33009315487397359331772042138901561222348873965585665000048850246785639202830690055501470731241662591852962038362091582268283496423488529661918896686391138261 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 115802319185319555715747560986672132408793188852655386575753588348499861542362710349612050675019989230573669115305977850706808968084090636298550200365922385920) * (2208753951746359934153510303243105552841056611111743670954772726984021406981710631363144887447738442050431616121406132711540393220598042226763729102438400000000000000000000 : Int) = (7025355143368496038846859841469262395421699167068603456539718794586038547102148647690778691588891737133776445792064283093377243231322527052394727626043314531280847798021439 : Int) * 115802319185319555715747560986672132408793188852655386575753588348499861542362710349612050675019989230573669115305977850706808968084090636298550200365922385920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))))) + ((q11EdgeS000G028082F02LogK : Rat) * L2.lo)) = N3.frac (7025355143368496038846859841469262395421699167068603456539718794586038547102148647690778691588891737133776445792064283093377243231322527052394727626043314531280847798021439) (2208753951746359934153510303243105552841056611111743670954772726984021406981710631363144887447738442050431616121406132711540393220598042226763729102438400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (300785244637193651209733924640706837425436854162741263833126203502597042967175871037953378376675296702788750948846695716121581735283352302074156364586811392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72620961477030831092485616444983059185480652592625699806208265176608160577855300950635943495478548722090876906094083367054765844556984 : Int) * 300785244637193651209733924640706837425436854162741263833126203502597042967175871037953378376675296702788750948846695716121581735283352302074156364586811392 + (5631071646786514141703806617395954928272296082750494343759532737268856212694235898858338515338666484471715954900288427050733505884018603306522709 : Int) * 254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555) * (38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640 : Int) = (-11003105161020478054582142083263210042317996223605332338776989867363599665044556923908969696373580645014062948439623432331687135864807910043741524046789550777 : Int) * 254766741960189336823445092171243566683769450912138780005774858824211290270604101457082841275735875691741409944053267413382540731731555 * 300785244637193651209733924640706837425436854162741263833126203502597042967175871037953378376675296702788750948846695716121581735283352302074156364586811392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))))) = N3.frac (-11003105161020478054582142083263210042317996223605332338776989867363599665044556923908969696373580645014062948439623432331687135864807910043741524046789550777) (38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826808043638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11003105161020478054582142083263210042317996223605332338776989867363599665044556923908969696373580645014062948439623432331687135864807910043741524046789550777 : Int) * 826808043638 + (1 : Int) * 38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640) * (38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640 : Int) = (-11003105160973791555389502760143226033915769162248225780241671961036638952093559398374838171854257476978135716250612201057078582340651300969387393351270605497 : Int) * 38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640 * 826808043638 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))))) + ((q11EdgeS000G028082F02LogUp - q11EdgeS000G028082F02LogDown) / q11EdgeS000G028082F02LogDown)) = N3.frac (-11003105160973791555389502760143226033915769162248225780241671961036638952093559398374838171854257476978135716250612201057078582340651300969387393351270605497) (38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (736251317248786644717836767747701850947018870370581223651590908994673802327236877121048295815912814016810538707135377570513464406866014075587909700812800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11003105160973791555389502760143226033915769162248225780241671961036638952093559398374838171854257476978135716250612201057078582340651300969387393351270605497 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640) * (736251317248786644717836767747701850947018870370581223651590908994673802327236877121048295815912814016810538707135377570513464406866014075587909700812800000000000000000000 : Int) = (2341785047817956223727396588076414395499327885781483619839969692519706071584942568602051756470784446846681936035972180752410716405896676523411327725940065408383115539771627 : Int) * 38600773061773185238582520328890710802931062950885128858584529449499953847454236783204016891673329743524556371768659283568936322694696878766183400121974128640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))))) + ((q11EdgeS000G028082F02LogUp - q11EdgeS000G028082F02LogDown) / q11EdgeS000G028082F02LogDown)) + ((q11EdgeS000G028082F02LogK : Rat) * L2.hi)) = N3.frac (2341785047817956223727396588076414395499327885781483619839969692519706071584942568602051756470784446846681936035972180752410716405896676523411327725940065408383115539771627) (736251317248786644717836767747701850947018870370581223651590908994673802327236877121048295815912814016810538707135377570513464406866014075587909700812800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2208753951746359934153510303243105552841056611111743670954772726984021406981710631363144887447738442050431616121406132711540393220598042226763729102438400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497202421882 : Int) * 2208753951746359934153510303243105552841056611111743670954772726984021406981710631363144887447738442050431616121406132711540393220598042226763729102438400000000000000000000 ≤ (7025355143368496038846859841469262395421699167068603456539718794586038547102148647690778691588891737133776445792064283093377243231322527052394727626043314531280847798021439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 780806370172714206365025445471714951526162168029804137194580995593903687107615275580652453351886699715582865103122448560822664770504554949702418853890632615857667035889664 rfl
  have hInt115 : (7025355143368496038846859841469262395421699167068603456539718794586038547102148647690778691588891737133776445792064283093377243231322527052394727626043314531280847798021439 : Int) * 1099511627776 < ((3497202421882 : Int)+1) * 2208753951746359934153510303243105552841056611111743670954772726984021406981710631363144887447738442050431616121406132711540393220598042226763729102438400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1427947581573645727788484857771390601314894443081939533760191731390117719874095355782492434095851742334848751018283684150717728450093487277061310248547767384142332964110335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))))) + ((q11EdgeS000G028082F02LogK : Rat) * L2.lo))) = N3.frac (3497202421882) 1099511627776 := root129_rdn_cert (3497202421882 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (736251317248786644717836767747701850947018870370581223651590908994673802327236877121048295815912814016810538707135377570513464406866014075587909700812800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497202421925 : Int)-1) * 736251317248786644717836767747701850947018870370581223651590908994673802327236877121048295815912814016810538707135377570513464406866014075587909700812800000000000000000000 < (2341785047817956223727396588076414395499327885781483619839969692519706071584942568602051756470784446846681936035972180752410716405896676523411327725940065408383115539771627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627114114455390873248140952013005541820401936622607157014336210263749596539990885409059301603014979005895169993728419610168569414201710490623345647402363368582470069911551 rfl
  have hInt119 : (2341785047817956223727396588076414395499327885781483619839969692519706071584942568602051756470784446846681936035972180752410716405896676523411327725940065408383115539771627 : Int) * 1099511627776 ≤ (3497202421925 : Int) * 736251317248786644717836767747701850947018870370581223651590908994673802327236877121048295815912814016810538707135377570513464406866014075587909700812800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109137202793395771469695815734696309126616933747974066637254698730924205787245991711988994212897835010915368713406957960344894992664303584964564053410436631417529930088448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))))) + ((q11EdgeS000G028082F02LogUp - q11EdgeS000G028082F02LogDown) / q11EdgeS000G028082F02LogDown)) + ((q11EdgeS000G028082F02LogK : Rat) * L2.hi))) = N3.frac (3497202421925) 1099511627776 := root129_rup_cert (3497202421925 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082F02LogPositive.lo = N3.frac (1748601210941) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G028082F02LogPositive.hi = N3.frac (3497202421925) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497202421882 : Int) * 549755813888 = (1748601210941 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))))) + ((q11EdgeS000G028082F02LogK : Rat) * L2.lo))) = q11EdgeS000G028082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497202421925 : Int) * 1099511627776 = (3497202421925 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082F02LogY * q11EdgeS000G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F02LogY) * q11EdgeS000G028082F02LogP6) / ((1 : Rat) - (q11EdgeS000G028082F02LogY ^ 2))))) + ((q11EdgeS000G028082F02LogUp - q11EdgeS000G028082F02LogDown) / q11EdgeS000G028082F02LogDown)) + ((q11EdgeS000G028082F02LogK : Rat) * L2.hi))) = q11EdgeS000G028082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082F02LogValue : QI := ⟨((1748601210941 : Rat) / 549755813888), ((3497202421925 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082F02LogValue_exact : logI q11EdgeS000G028082F02LogArgument = q11EdgeS000G028082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082F02LogArgument q11EdgeS000G028082F02LogK q11EdgeS000G028082F02LogPositive q11EdgeS000G028082F02LogValue q11EdgeS000G028082F02LogK_exact q11EdgeS000G028082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F02LogArgument = N3.frac (602157251500705958639815256099267253795258761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (602157251500705958639815256099267253795258761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602157251500705958639815256099267253795258760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F02LogPositive.lo = N3.frac (1748601210941) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G028082F02LogPositive.hi = N3.frac (3497202421925) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082F02LogValue.lo = N3.frac (1748601210941) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G028082F02LogValue.hi = N3.frac (3497202421925) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748601210941 : Int) * 549755813888 = (1748601210941 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G028082F02LogPositive.lo = q11EdgeS000G028082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497202421925 : Int) * 1099511627776 = (3497202421925 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082F02LogPositive.hi = q11EdgeS000G028082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082F02AtanMagnitude : Rat := ((24537615764048574683069 : Rat) / 250328018050000000000)
def q11EdgeS000G028082F02AtanReduced : Rat := ((250328018050000000000 : Rat) / 24537615764048574683069)
def q11EdgeS000G028082F02AtanRatio : Rat := ((250328018050000000000 : Rat) / 24537615764048574683069)
def q11EdgeS000G028082F02AtanDown : Rat := ((11217005321 : Rat) / 1099511627776)
def q11EdgeS000G028082F02AtanUp : Rat := ((5608502661 : Rat) / 549755813888)
def q11EdgeS000G028082F02AtanIndex : Nat := 0
theorem q11EdgeS000G028082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082F02AtanArgument = q11EdgeS000G028082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082F02AtanArgument = N3.frac (24537615764048574683069) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (24537615764048574683069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24537615764048574683069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082F02AtanMagnitude = N3.frac (24537615764048574683069) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24537615764048574683069 : Int) * 250328018050000000000 = (24537615764048574683069 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082F02AtanArgument = q11EdgeS000G028082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082F02AtanMagnitude = q11EdgeS000G028082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G028082F02AtanMagnitude = N3.frac (24537615764048574683069) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (24537615764048574683069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24287287745998574683068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (24537615764048574683069 : Int) = (250328018050000000000 : Int) * 1 * (24537615764048574683069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082F02AtanMagnitude) = N3.frac (250328018050000000000) (24537615764048574683069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082F02AtanReduced = N3.frac (250328018050000000000) (24537615764048574683069) := rfl
  have hInt14 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 24537615764048574683069 = (250328018050000000000 : Int) * 24537615764048574683069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082F02AtanMagnitude) = q11EdgeS000G028082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082F02AtanIndex_exact : atIdx q11EdgeS000G028082F02AtanReduced = q11EdgeS000G028082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G028082F02AtanReduced = N3.frac (250328018050000000000) (24537615764048574683069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24537615764048574683069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24537615764048574683068 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 24537615764048574683069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22534991619648574683068 rfl
  have hBridge13 : q11EdgeS000G028082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082F02AtanIndex]
theorem q11EdgeS000G028082F02AtanRatio_exact : (q11EdgeS000G028082F02AtanReduced - (q11EdgeS000G028082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082F02AtanReduced * ((q11EdgeS000G028082F02AtanIndex : Rat) / 4)) = q11EdgeS000G028082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G028082F02AtanReduced = N3.frac (250328018050000000000) (24537615764048574683069) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 24537615764048574683069) * (24537615764048574683069 : Int) = (250328018050000000000 : Int) * 24537615764048574683069 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082F02AtanReduced - ((q11EdgeS000G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (24537615764048574683069) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24537615764048574683069 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082F02AtanReduced * ((q11EdgeS000G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082F02AtanReduced * ((q11EdgeS000G028082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (24537615764048574683069 : Int) = (250328018050000000000 : Int) * 24537615764048574683069 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F02AtanReduced - ((q11EdgeS000G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F02AtanReduced * ((q11EdgeS000G028082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (24537615764048574683069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082F02AtanRatio = N3.frac (250328018050000000000) (24537615764048574683069) := rfl
  have hInt35 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24537615764048574683069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 24537615764048574683069 = (250328018050000000000 : Int) * 24537615764048574683069 := rfl
  have hBridge38 : ((q11EdgeS000G028082F02AtanReduced - ((q11EdgeS000G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F02AtanReduced * ((q11EdgeS000G028082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082F02AtanDown_exact : rdn q11EdgeS000G028082F02AtanRatio = q11EdgeS000G028082F02AtanDown := by
  have hBridge1 : q11EdgeS000G028082F02AtanRatio = N3.frac (250328018050000000000) (24537615764048574683069) := rfl
  have hInt2 : 0 < (24537615764048574683069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11217005321 : Int) * 24537615764048574683069 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14109066634349138389851 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((11217005321 : Int)+1) * 24537615764048574683069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10428549129699436293217 rfl
  have hBridge5 : (rdn q11EdgeS000G028082F02AtanRatio) = N3.frac (11217005321) 1099511627776 := root129_rdn_cert (11217005321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11217005321 : Int) * 1099511627776 = (11217005321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082F02AtanRatio) = q11EdgeS000G028082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082F02AtanUp_exact : rup q11EdgeS000G028082F02AtanRatio = q11EdgeS000G028082F02AtanUp := by
  have hBridge1 : q11EdgeS000G028082F02AtanRatio = N3.frac (250328018050000000000) (24537615764048574683069) := rfl
  have hInt2 : 0 < (24537615764048574683069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11217005322 : Int)-1) * 24537615764048574683069 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14109066634349138389850 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (11217005322 : Int) * 24537615764048574683069 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10428549129699436293218 rfl
  have hBridge5 : (rup q11EdgeS000G028082F02AtanRatio) = N3.frac (11217005322) 1099511627776 := root129_rup_cert (11217005322 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F02AtanUp = N3.frac (5608502661) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11217005322 : Int) * 549755813888 = (5608502661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082F02AtanRatio) = q11EdgeS000G028082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082F02AtanH0 : Rat := ((8947185437850777516409485176869993895243083712797699264033610841970982427922906080636054338253839318655917398498460760287893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G028082F02AtanH1 : Rat := ((2466910979305478605428897260140306560277266017601909142057107587240556306601029281883739914118358267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G028082F02AtanH2 : Rat := ((1224333998747593635590768352447591413630334965135827267278451212590952626293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G028082F02AtanH3 : Rat := ((144676950738036854332074890769188105134130878644895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G028082F02AtanH4 : Rat := ((13297051624885578840950567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G028082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F02AtanP1 : Rat := ((125821208371342313041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G028082F02AtanP2 : Rat := ((15830976476024740954560660510640038667681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G028082F02AtanP3 : Rat := ((1991872589911727367094581801536024470300154128850342471527921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G028082F02AtanP4 : Rat := ((250619816184448725515287815032761772371697648566973782727441149450746869553917761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G028082F02AtanP5 : Rat := ((31533288114131031694237372181414137617136750900285043469856963652414877729736463066817009233231821201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G028082F02AtanP6 : Rat := ((3967556414441652424144922913704908799618301232554800872629201942272849477236543546235837879262478229699989136544282582241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G028082F02AtanH6_exact : hsum (-q11EdgeS000G028082F02AtanDown ^ 2) 6 0 = q11EdgeS000G028082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge8 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (-125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082F02AtanH5_exact : hsum (-q11EdgeS000G028082F02AtanDown ^ 2) 5 1 = q11EdgeS000G028082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge8 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (-125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-125821208371342313041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH6)) = q11EdgeS000G028082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F02AtanDown ^ 2) 5 0 q11EdgeS000G028082F02AtanH6 q11EdgeS000G028082F02AtanH5 q11EdgeS000G028082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7001ff3b1f3181ae : q11EdgeS000G028082F02AtanH4 = N3.frac (13297051624885578840950567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanH4_exact : hsum (-q11EdgeS000G028082F02AtanDown ^ 2) 4 2 = q11EdgeS000G028082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge8 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (-125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F02AtanH4 = N3.frac (13297051624885578840950567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7001ff3b1f3181ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-125821208371342313041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-125821208371342313041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH5) = N3.frac (-125821208371342313041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-125821208371342313041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297051624885578840950567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH5)) = N3.frac (13297051624885578840950567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297051624885578840950567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297051624885578840950567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH5)) = q11EdgeS000G028082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F02AtanDown ^ 2) 4 1 q11EdgeS000G028082F02AtanH5 q11EdgeS000G028082F02AtanH4 q11EdgeS000G028082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cdffb6cc9e594d05 : q11EdgeS000G028082F02AtanH3 = N3.frac (144676950738036854332074890769188105134130878644895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanH3_exact : hsum (-q11EdgeS000G028082F02AtanDown ^ 2) 3 3 = q11EdgeS000G028082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge8 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (-125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F02AtanH3 = N3.frac (144676950738036854332074890769188105134130878644895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdffb6cc9e594d05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F02AtanH4 = N3.frac (13297051624885578840950567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7001ff3b1f3181ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-125821208371342313041 : Int) * (13297051624885578840950567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1673051103219224298558238531987687400920444247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH4) = N3.frac (-1673051103219224298558238531987687400920444247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1673051103219224298558238531987687400920444247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144676950738036854332074890769188105134130878644895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH4)) = N3.frac (144676950738036854332074890769188105134130878644895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144676950738036854332074890769188105134130878644895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144676950738036854332074890769188105134130878644895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH4)) = q11EdgeS000G028082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F02AtanDown ^ 2) 3 2 q11EdgeS000G028082F02AtanH4 q11EdgeS000G028082F02AtanH3 q11EdgeS000G028082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6e4dda0662291b12 : q11EdgeS000G028082F02AtanH2 = N3.frac (1224333998747593635590768352447591413630334965135827267278451212590952626293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanH2_exact : hsum (-q11EdgeS000G028082F02AtanDown ^ 2) 2 4 = q11EdgeS000G028082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge8 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (-125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F02AtanH2 = N3.frac (1224333998747593635590768352447591413630334965135827267278451212590952626293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e4dda0662291b12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F02AtanH3 = N3.frac (144676950738036854332074890769188105134130878644895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdffb6cc9e594d05
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-125821208371342313041 : Int) * (144676950738036854332074890769188105134130878644895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-18203428765340962091363113450223567622275079795334139964376980966575695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH3) = N3.frac (-18203428765340962091363113450223567622275079795334139964376980966575695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-18203428765340962091363113450223567622275079795334139964376980966575695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224333998747593635590768352447591413630334965135827267278451212590952626293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH3)) = N3.frac (1224333998747593635590768352447591413630334965135827267278451212590952626293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224333998747593635590768352447591413630334965135827267278451212590952626293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224333998747593635590768352447591413630334965135827267278451212590952626293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH3)) = q11EdgeS000G028082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F02AtanDown ^ 2) 2 3 q11EdgeS000G028082F02AtanH3 q11EdgeS000G028082F02AtanH2 q11EdgeS000G028082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ce1f2c9285ce809 : q11EdgeS000G028082F02AtanH1 = N3.frac (2466910979305478605428897260140306560277266017601909142057107587240556306601029281883739914118358267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanH1_exact : hsum (-q11EdgeS000G028082F02AtanDown ^ 2) 1 5 = q11EdgeS000G028082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge8 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (-125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F02AtanH1 = N3.frac (2466910979305478605428897260140306560277266017601909142057107587240556306601029281883739914118358267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ce1f2c9285ce809
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F02AtanH2 = N3.frac (1224333998747593635590768352447591413630334965135827267278451212590952626293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e4dda0662291b12
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-125821208371342313041 : Int) * (1224333998747593635590768352447591413630334965135827267278451212590952626293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-154047183172539737352810485526132088857705720024807231725469794107476675610553392781296293387013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH2) = N3.frac (-154047183172539737352810485526132088857705720024807231725469794107476675610553392781296293387013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-154047183172539737352810485526132088857705720024807231725469794107476675610553392781296293387013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466910979305478605428897260140306560277266017601909142057107587240556306601029281883739914118358267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH2)) = N3.frac (2466910979305478605428897260140306560277266017601909142057107587240556306601029281883739914118358267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466910979305478605428897260140306560277266017601909142057107587240556306601029281883739914118358267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466910979305478605428897260140306560277266017601909142057107587240556306601029281883739914118358267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH2)) = q11EdgeS000G028082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F02AtanDown ^ 2) 1 4 q11EdgeS000G028082F02AtanH2 q11EdgeS000G028082F02AtanH1 q11EdgeS000G028082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f8c908a2ac383d5e : q11EdgeS000G028082F02AtanH0 = N3.frac (8947185437850777516409485176869993895243083712797699264033610841970982427922906080636054338253839318655917398498460760287893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanH0_exact : hsum (-q11EdgeS000G028082F02AtanDown ^ 2) 0 6 = q11EdgeS000G028082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge8 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (-125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F02AtanH0 = N3.frac (8947185437850777516409485176869993895243083712797699264033610841970982427922906080636054338253839318655917398498460760287893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8c908a2ac383d5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F02AtanH1 = N3.frac (2466910979305478605428897260140306560277266017601909142057107587240556306601029281883739914118358267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ce1f2c9285ce809
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-125821208371342313041 : Int) * (2466910979305478605428897260140306560277266017601909142057107587240556306601029281883739914118358267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-310389720360746748274754120442249309346859355560207924623828442361582365448658755666810861838267269487092387109304259947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH1) = N3.frac (-310389720360746748274754120442249309346859355560207924623828442361582365448658755666810861838267269487092387109304259947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-310389720360746748274754120442249309346859355560207924623828442361582365448658755666810861838267269487092387109304259947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947185437850777516409485176869993895243083712797699264033610841970982427922906080636054338253839318655917398498460760287893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH1)) = N3.frac (8947185437850777516409485176869993895243083712797699264033610841970982427922906080636054338253839318655917398498460760287893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947185437850777516409485176869993895243083712797699264033610841970982427922906080636054338253839318655917398498460760287893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947185437850777516409485176869993895243083712797699264033610841970982427922906080636054338253839318655917398498460760287893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F02AtanDown ^ 2)) * q11EdgeS000G028082F02AtanH1)) = q11EdgeS000G028082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F02AtanDown ^ 2) 0 5 q11EdgeS000G028082F02AtanH1 q11EdgeS000G028082F02AtanH0 q11EdgeS000G028082F02AtanH1_exact hBridge33
theorem q11EdgeS000G028082F02AtanP0_exact : (q11EdgeS000G028082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f0cd7962b20dd14 : q11EdgeS000G028082F02AtanP1 = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanP1_exact : (q11EdgeS000G028082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G028082F02AtanP1 = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f0cd7962b20dd14
  have hBridge2 : q11EdgeS000G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge10 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (125821208371342313041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F02AtanP0 * (q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125821208371342313041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (125821208371342313041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F02AtanP0 * (q11EdgeS000G028082F02AtanDown ^ 2)) = q11EdgeS000G028082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02AtanDown ^ 2) 0 q11EdgeS000G028082F02AtanP0 q11EdgeS000G028082F02AtanP1 q11EdgeS000G028082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8522289ca1cc25b3 : q11EdgeS000G028082F02AtanP2 = N3.frac (15830976476024740954560660510640038667681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanP2_exact : (q11EdgeS000G028082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G028082F02AtanP2 = N3.frac (15830976476024740954560660510640038667681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8522289ca1cc25b3
  have hBridge2 : q11EdgeS000G028082F02AtanP1 = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f0cd7962b20dd14
  have hBridge3 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge10 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125821208371342313041 : Int) * (125821208371342313041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15830976476024740954560660510640038667681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F02AtanP1 * (q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (15830976476024740954560660510640038667681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15830976476024740954560660510640038667681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15830976476024740954560660510640038667681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F02AtanP1 * (q11EdgeS000G028082F02AtanDown ^ 2)) = q11EdgeS000G028082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02AtanDown ^ 2) 1 q11EdgeS000G028082F02AtanP1 q11EdgeS000G028082F02AtanP2 q11EdgeS000G028082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_02bb7449e5bd636e : q11EdgeS000G028082F02AtanP3 = N3.frac (1991872589911727367094581801536024470300154128850342471527921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanP3_exact : (q11EdgeS000G028082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G028082F02AtanP3 = N3.frac (1991872589911727367094581801536024470300154128850342471527921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02bb7449e5bd636e
  have hBridge2 : q11EdgeS000G028082F02AtanP2 = N3.frac (15830976476024740954560660510640038667681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8522289ca1cc25b3
  have hBridge3 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge10 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15830976476024740954560660510640038667681 : Int) * (125821208371342313041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1991872589911727367094581801536024470300154128850342471527921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F02AtanP2 * (q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (1991872589911727367094581801536024470300154128850342471527921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1991872589911727367094581801536024470300154128850342471527921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1991872589911727367094581801536024470300154128850342471527921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F02AtanP2 * (q11EdgeS000G028082F02AtanDown ^ 2)) = q11EdgeS000G028082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02AtanDown ^ 2) 2 q11EdgeS000G028082F02AtanP2 q11EdgeS000G028082F02AtanP3 q11EdgeS000G028082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8257742b6ae8ae33 : q11EdgeS000G028082F02AtanP4 = N3.frac (250619816184448725515287815032761772371697648566973782727441149450746869553917761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanP4_exact : (q11EdgeS000G028082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G028082F02AtanP4 = N3.frac (250619816184448725515287815032761772371697648566973782727441149450746869553917761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8257742b6ae8ae33
  have hBridge2 : q11EdgeS000G028082F02AtanP3 = N3.frac (1991872589911727367094581801536024470300154128850342471527921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02bb7449e5bd636e
  have hBridge3 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge10 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1991872589911727367094581801536024470300154128850342471527921 : Int) * (125821208371342313041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (250619816184448725515287815032761772371697648566973782727441149450746869553917761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F02AtanP3 * (q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (250619816184448725515287815032761772371697648566973782727441149450746869553917761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250619816184448725515287815032761772371697648566973782727441149450746869553917761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (250619816184448725515287815032761772371697648566973782727441149450746869553917761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F02AtanP3 * (q11EdgeS000G028082F02AtanDown ^ 2)) = q11EdgeS000G028082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02AtanDown ^ 2) 3 q11EdgeS000G028082F02AtanP3 q11EdgeS000G028082F02AtanP4 q11EdgeS000G028082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_62d2916f694a11f4 : q11EdgeS000G028082F02AtanP5 = N3.frac (31533288114131031694237372181414137617136750900285043469856963652414877729736463066817009233231821201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanP5_exact : (q11EdgeS000G028082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G028082F02AtanP5 = N3.frac (31533288114131031694237372181414137617136750900285043469856963652414877729736463066817009233231821201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62d2916f694a11f4
  have hBridge2 : q11EdgeS000G028082F02AtanP4 = N3.frac (250619816184448725515287815032761772371697648566973782727441149450746869553917761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8257742b6ae8ae33
  have hBridge3 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge10 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250619816184448725515287815032761772371697648566973782727441149450746869553917761 : Int) * (125821208371342313041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (31533288114131031694237372181414137617136750900285043469856963652414877729736463066817009233231821201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F02AtanP4 * (q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (31533288114131031694237372181414137617136750900285043469856963652414877729736463066817009233231821201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31533288114131031694237372181414137617136750900285043469856963652414877729736463066817009233231821201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (31533288114131031694237372181414137617136750900285043469856963652414877729736463066817009233231821201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F02AtanP4 * (q11EdgeS000G028082F02AtanDown ^ 2)) = q11EdgeS000G028082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02AtanDown ^ 2) 4 q11EdgeS000G028082F02AtanP4 q11EdgeS000G028082F02AtanP5 q11EdgeS000G028082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_11ff474c0b4c8845 : q11EdgeS000G028082F02AtanP6 = N3.frac (3967556414441652424144922913704908799618301232554800872629201942272849477236543546235837879262478229699989136544282582241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanP6_exact : (q11EdgeS000G028082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G028082F02AtanP6 = N3.frac (3967556414441652424144922913704908799618301232554800872629201942272849477236543546235837879262478229699989136544282582241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_11ff474c0b4c8845
  have hBridge2 : q11EdgeS000G028082F02AtanP5 = N3.frac (31533288114131031694237372181414137617136750900285043469856963652414877729736463066817009233231821201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62d2916f694a11f4
  have hBridge3 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11217005321 : Int) * (11217005321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125821208371342313041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F02AtanDown ^ 2) = (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanDown) := pow_two q11EdgeS000G028082F02AtanDown
  have hBridge10 : (q11EdgeS000G028082F02AtanDown ^ 2) = N3.frac (125821208371342313041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31533288114131031694237372181414137617136750900285043469856963652414877729736463066817009233231821201 : Int) * (125821208371342313041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3967556414441652424144922913704908799618301232554800872629201942272849477236543546235837879262478229699989136544282582241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F02AtanP5 * (q11EdgeS000G028082F02AtanDown ^ 2)) = N3.frac (3967556414441652424144922913704908799618301232554800872629201942272849477236543546235837879262478229699989136544282582241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3967556414441652424144922913704908799618301232554800872629201942272849477236543546235837879262478229699989136544282582241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3967556414441652424144922913704908799618301232554800872629201942272849477236543546235837879262478229699989136544282582241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F02AtanP5 * (q11EdgeS000G028082F02AtanDown ^ 2)) = q11EdgeS000G028082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F02AtanDown ^ 2) 5 q11EdgeS000G028082F02AtanP5 q11EdgeS000G028082F02AtanP6 q11EdgeS000G028082F02AtanP5_exact hBridge19
def q11EdgeS000G028082F02AtanSeries : QI := ⟨((1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Rat) / (45045 * 2 ^ 520)), ((1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G028082F02AtanShifted : QI := ⟨((1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Rat) / (45045 * 2 ^ 520)), ((1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G028082F02AtanPositive : QI := ⟨((4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G028082F02AtanValue : QI := ⟨((214486526247 : Rat) / 137438953472), ((857946104989 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4b3023012d9d794f : q11EdgeS000G028082F02AtanSeries.lo = N3.frac (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de4ca47e9463d2ba : q11EdgeS000G028082F02AtanSeries.hi = N3.frac (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanSeries_exact : atser q11EdgeS000G028082F02AtanRatio = q11EdgeS000G028082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082F02AtanRatio q11EdgeS000G028082F02AtanDown q11EdgeS000G028082F02AtanUp q11EdgeS000G028082F02AtanH0 q11EdgeS000G028082F02AtanP6 q11EdgeS000G028082F02AtanSeries
    q11EdgeS000G028082F02AtanDown_exact q11EdgeS000G028082F02AtanUp_exact q11EdgeS000G028082F02AtanH0_exact q11EdgeS000G028082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F02AtanDown = N3.frac (11217005321) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082F02AtanUp = N3.frac (5608502661) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082F02AtanH0 = N3.frac (8947185437850777516409485176869993895243083712797699264033610841970982427922906080636054338253839318655917398498460760287893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8c908a2ac383d5e
  have hBridge7 : q11EdgeS000G028082F02AtanP6 = N3.frac (3967556414441652424144922913704908799618301232554800872629201942272849477236543546235837879262478229699989136544282582241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_11ff474c0b4c8845
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11217005321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11217005321 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11217005321 : Int) * (8947185437850777516409485176869993895243083712797699264033610841970982427922906080636054338253839318655917398498460760287893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (100360626664345886205552360043821347648179186594900228441222796737231800021608736484277876576638449486042440027093711758459001272878653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanH0) = N3.frac (100360626664345886205552360043821347648179186594900228441222796737231800021608736484277876576638449486042440027093711758459001272878653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11217005321 : Int) * (3967556414441652424144922913704908799618301232554800872629201942272849477236543546235837879262478229699989136544282582241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (44504101412159696485666149198162785829138207694548059812377201446458087419994377333775603012580573858191438378259413277124917104361 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanP6) = N3.frac (44504101412159696485666149198162785829138207694548059812377201446458087419994377333775603012580573858191438378259413277124917104361) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44504101412159696485666149198162785829138207694548059812377201446458087419994377333775603012580573858191438378259413277124917104361 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (44504101412159696485666149198162785829138207694548059812377201446458087419994377333775603012580573858191438378259413277124917104361 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanP6) / (13 : Rat)) = N3.frac (44504101412159696485666149198162785829138207694548059812377201446458087419994377333775603012580573858191438378259413277124917104361) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((100360626664345886205552360043821347648179186594900228441222796737231800021608736484277876576638449486042440027093711758459001272878653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (44504101412159696485666149198162785829138207694548059812377201446458087419994377333775603012580573858191438378259413277124917104361 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanH0) - ((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanP6) / (13 : Rat))) = N3.frac (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((100360626664345886205552360043821347648179186594900228441222796737231800021608736484277876576638449486042440027093711758459001272878653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (44504101412159696485666149198162785829138207694548059812377201446458087419994377333775603012580573858191438378259413277124917104361 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1577271187014018050360386805374177078331208641495469910973761424552304327618292660793381100400663412543799749710334759308857609920406007501637180358324476202929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanH0) + ((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanP6) / (13 : Rat))) = N3.frac (1577271187014018050360386805374177078331208641495469910973761424552304327618292660793381100400663412543799749710334759308857609920406007501637180358324476202929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5608502661 : Int) * 1099511627776 - (11217005321 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G028082F02AtanUp - q11EdgeS000G028082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1577271187014018050360386805374177078331208641495469910973761424552304327618292660793381100400663412543799749710334759308857609920406007501637180358324476202929 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanH0) + ((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F02AtanUp - q11EdgeS000G028082F02AtanDown)) = N3.frac (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082F02AtanSeries.lo = N3.frac (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b3023012d9d794f
  have hBridge52 : q11EdgeS000G028082F02AtanSeries.hi = N3.frac (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de4ca47e9463d2ba
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanH0) - ((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanP6) / (13 : Rat))) = q11EdgeS000G028082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanH0) + ((q11EdgeS000G028082F02AtanDown * q11EdgeS000G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F02AtanUp - q11EdgeS000G028082F02AtanDown)) = q11EdgeS000G028082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b270d667bfbb4ddf : q11EdgeS000G028082F02AtanShifted.lo = N3.frac (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e583348bbbdcec33 : q11EdgeS000G028082F02AtanShifted.hi = N3.frac (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanShifted_exact : atanS q11EdgeS000G028082F02AtanReduced = q11EdgeS000G028082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082F02AtanReduced q11EdgeS000G028082F02AtanRatio q11EdgeS000G028082F02AtanIndex q11EdgeS000G028082F02AtanSeries q11EdgeS000G028082F02AtanShifted
    q11EdgeS000G028082F02AtanIndex_exact q11EdgeS000G028082F02AtanRatio_exact q11EdgeS000G028082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F02AtanSeries.lo = N3.frac (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b3023012d9d794f
  have hBridge5 : q11EdgeS000G028082F02AtanSeries.hi = N3.frac (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de4ca47e9463d2ba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082F02AtanSeries.lo) = N3.frac (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082F02AtanSeries.hi) = N3.frac (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082F02AtanShifted.lo = N3.frac (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b270d667bfbb4ddf
  have hBridge17 : q11EdgeS000G028082F02AtanShifted.hi = N3.frac (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e583348bbbdcec33
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082F02AtanSeries.lo) = q11EdgeS000G028082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082F02AtanSeries.hi) = q11EdgeS000G028082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c4d7358d7f975ea2 : q11EdgeS000G028082F02AtanPositive.lo = N3.frac (4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_835b9937be7f1013 : q11EdgeS000G028082F02AtanPositive.hi = N3.frac (4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F02AtanPositive_exact : atanP q11EdgeS000G028082F02AtanMagnitude = q11EdgeS000G028082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082F02AtanMagnitude q11EdgeS000G028082F02AtanReduced q11EdgeS000G028082F02AtanShifted q11EdgeS000G028082F02AtanPositive
    q11EdgeS000G028082F02AtanReduced_exact q11EdgeS000G028082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F02AtanMagnitude = N3.frac (24537615764048574683069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (24537615764048574683069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24287287745998574683068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082F02AtanShifted.lo = N3.frac (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b270d667bfbb4ddf
  have hBridge24 : q11EdgeS000G028082F02AtanShifted.hi = N3.frac (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e583348bbbdcec33
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1577271187154637213809370675436761125547241817737915514310105050042755052864617530768517442758982600956294745551229163421221371248731461566110721169946317180849 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F02AtanShifted.hi) = N3.frac (4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1577271187014018050360386496960754292064511995829055967705655628624525004400238161019375076446117591982764826645405882125480772653738046163903169882648942981199 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F02AtanShifted.lo) = N3.frac (4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082F02AtanPositive.lo = N3.frac (4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4d7358d7f975ea2
  have hBridge46 : q11EdgeS000G028082F02AtanPositive.hi = N3.frac (4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_835b9937be7f1013
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F02AtanShifted.hi) = q11EdgeS000G028082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F02AtanShifted.lo) = q11EdgeS000G028082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082F02AtanValue_exact : atanI q11EdgeS000G028082F02AtanArgument = q11EdgeS000G028082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082F02AtanArgument q11EdgeS000G028082F02AtanMagnitude q11EdgeS000G028082F02AtanPositive q11EdgeS000G028082F02AtanValue
    q11EdgeS000G028082F02AtanMagnitude_exact q11EdgeS000G028082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F02AtanArgument = N3.frac (24537615764048574683069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (24537615764048574683069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24537615764048574683069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F02AtanPositive.lo = N3.frac (4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4d7358d7f975ea2
  have hBridge10 : q11EdgeS000G028082F02AtanPositive.hi = N3.frac (4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_835b9937be7f1013
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715892209976 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 293767822377875136894673939866671571556480103013795127666648214124374449644824648153955057961042719194047555999944408818168321818017010805622435557554141120112748749737951232 rfl
  have hInt13 : (4602190535268159924976806351545126331294729759316957906900926348871000423389418786432050675571338428378460724819641473766742395916944674590489992654658033743307865751849124307 : Int) * 1099511627776 < ((1715892209976 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2655229776275759073800208658005312504675492716266401941178848979393432487536146658340382968215364335983186257730574459154035504604171139796121234947714697279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G028082F02AtanPositive.lo) = N3.frac (1715892209976) 1099511627776 := root129_rdn_cert (1715892209976 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715892209978 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 293767838590167354808800655610482176379797669162581724594777625620151534209405365344965514254892845392645895254130412651796704037525873734040652387040356025878453218101428223 rfl
  have hInt17 : (4602190535270842022683067913987476053584981093042799675934057065274115086110667668459613281392055926225887743298794369357870199327695379423099416314190875707094820493535624749 : Int) * 1099511627776 ≤ (1715892209978 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2655229760063466855886081942261501899852175150117615344250719567897655402971565941149372511921514209784587918476388455320407122384662276867703018118228482374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G028082F02AtanPositive.hi) = N3.frac (1715892209978) 1099511627776 := root129_rup_cert (1715892209978 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082F02AtanValue.lo = N3.frac (214486526247) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G028082F02AtanValue.hi = N3.frac (857946104989) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715892209976 : Int) * 137438953472 = (214486526247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082F02AtanPositive.lo) = q11EdgeS000G028082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715892209978 : Int) * 549755813888 = (857946104989 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082F02AtanPositive.hi) = q11EdgeS000G028082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082F02 : EV := ⟨⟨((204360403767 : Rat) / 68719476736), ((1634883230189 : Rat) / 549755813888)⟩, ⟨((1748601210941 : Rat) / 1099511627776), ((3497202421925 : Rat) / 2199023255552)⟩, ⟨((214486526247 : Rat) / 137438953472), ((857946104989 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G028082F02AtU_exact : edge q11EdgeS000G028082F02U q11EdgeS000G028082Y = q11EdgeS000G028082F02 := by
  refine q11Edge082_exact q11EdgeS000G028082F02U q11EdgeS000G028082Y q11EdgeS000G028082F02LogArgument q11EdgeS000G028082F02AtanArgument q11EdgeS000G028082F02LogValue q11EdgeS000G028082F02AtanValue q11EdgeS000G028082F02
    q11EdgeS000G028082F02LogArgument_exact q11EdgeS000G028082F02AtanArgument_exact q11EdgeS000G028082F02LogValue_exact q11EdgeS000G028082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F02U = N3.frac (24537615764048574683069) (5002389890224093405000) := rfl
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
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (24537615764048574683069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24537615764048574683069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082F02LogValue.lo = N3.frac (1748601210941) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G028082F02LogValue.hi = N3.frac (3497202421925) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748601210941 : Int) * (1099511627776 : Int) = (1748601210941 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.lo) = N3.frac (1748601210941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497202421925 : Int) * (2199023255552 : Int) = (3497202421925 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.hi) = N3.frac (3497202421925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082F02AtanValue.lo = N3.frac (214486526247) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G028082F02AtanValue.hi = N3.frac (857946104989) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748601210941 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649089583165 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.lo) - (1 : Rat)) = N3.frac (649089583165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1100037170194099777829083283456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24537615764048574683069 : Int) * (649089583165 : Int) * (1100037170194099777829083283456000 : Int) = (3185422157629844466769125838586677 : Int) * 5002389890224093405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.lo) - (1 : Rat))) = N3.frac (3185422157629844466769125838586677) (1100037170194099777829083283456000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074255049017675564286214144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (214486526247 : Int) * (1074255049017675564286214144 : Int) = (83893729709126273059921875 : Int) * 1000477978044818681 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082F02AtanValue.lo) = N3.frac (83893729709126273059921875) (1074255049017675564286214144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1100037170194099777829083283456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074255049017675564286214144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1100037170194099777829083283456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3185422157629844466769125838586677 : Int) * 1074255049017675564286214144 + (83893729709126273059921875 : Int) * 1100037170194099777829083283456000) * (1100037170194099777829083283456000 : Int) = (3271329336851989770382485838586677 : Int) * 1100037170194099777829083283456000 * 1074255049017675564286214144 := rfl
  have hBridge57 : ((q11EdgeS000G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F02AtanValue.lo)) = N3.frac (3271329336851989770382485838586677) (1100037170194099777829083283456000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497202421925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298179166373 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298179166373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24537615764048574683069 : Int) * (1298179166373 : Int) * (11000371701940997778290832834560000 : Int) = (31854221577353562145545347097238737 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.hi) - (1 : Rat))) = N3.frac (31854221577353562145545347097238737) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (857946104989 : Int) * (4297020196070702257144856576 : Int) = (335574918836896229767890625 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082F02AtanValue.hi) = N3.frac (335574918836896229767890625) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31854221577353562145545347097238737 : Int) * 4297020196070702257144856576 + (335574918836896229767890625 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (32713293369576016493751147097238737 : Int) * 11000371701940997778290832834560000 * 4297020196070702257144856576 := rfl
  have hBridge77 : ((q11EdgeS000G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F02AtanValue.hi)) = N3.frac (32713293369576016493751147097238737) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1100037170194099777829083283456000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3269766460272 : Int) * 1100037170194099777829083283456000 ≤ (3271329336851989770382485838586677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324642285964206145093280676708352 rfl
  have hInt80 : (3271329336851989770382485838586677 : Int) * 1099511627776 < ((3269766460272 : Int)+1) * 1100037170194099777829083283456000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775394884229893632735802606747647 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F02AtanValue.lo))) = N3.frac (3269766460272) 1099511627776 := root129_rdn_cert (3269766460272 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3269766460378 : Int)-1) * 11000371701940997778290832834560000 < (32713293369576016493751147097238737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9422283992510386825520237523238911 rfl
  have hInt84 : (32713293369576016493751147097238737 : Int) * 1099511627776 ≤ (3269766460378 : Int) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1578087709430610952770595311321088 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F02AtanValue.hi))) = N3.frac (3269766460378) 1099511627776 := root129_rup_cert (3269766460378 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082F02.g.lo = N3.frac (204360403767) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3269766460272 : Int) * 68719476736 = (204360403767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F02AtanValue.lo))) = q11EdgeS000G028082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082F02.g.hi = N3.frac (1634883230189) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3269766460378 : Int) * 549755813888 = (1634883230189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F02AtanValue.hi))) = q11EdgeS000G028082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082F02.l.lo = N3.frac (1748601210941) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748601210941 : Int) * 1099511627776 = (1748601210941 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.lo) = q11EdgeS000G028082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082F02.l.hi = N3.frac (3497202421925) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497202421925 : Int) * 2199023255552 = (3497202421925 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F02LogValue.hi) = q11EdgeS000G028082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082F02.a.lo = N3.frac (214486526247) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214486526247 : Int) * 137438953472 = (214486526247 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G028082F02AtanValue.lo = q11EdgeS000G028082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082F02.a.hi = N3.frac (857946104989) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857946104989 : Int) * 549755813888 = (857946104989 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G028082F02AtanValue.hi = q11EdgeS000G028082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082F02_exact : edge (q11EdgeS000G028082X + frequencyEdge 2) q11EdgeS000G028082Y = q11EdgeS000G028082F02 := by
  rw [q11EdgeS000G028082F02U_exact]
  exact q11EdgeS000G028082F02AtU_exact

end Li2Lean.P0.Q11Data
end
